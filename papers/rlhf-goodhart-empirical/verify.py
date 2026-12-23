"""Independent 192-bit Arb check of every finite-grid secant, hits and misses."""
import csv
import gzip
from collections import defaultdict
from itertools import groupby, pairwise

import pandas as pd
from flint import arb, ctx

from analyze import OUT, ROOT, write
from data import TRUTH_CAL
from lexical import TEMPS

ctx.prec = 192
MARGIN = arb(1) / 100


def bf16(text):
    value = float(text)
    assert repr(value) == text
    numerator, _ = value.as_integer_ratio()
    odd = abs(numerator)
    while odd and odd % 2 == 0:
        odd //= 2
    assert odd.bit_length() <= 8 and arb(value).is_exact()
    return value


def blocks(rows, temp):
    grouped = defaultdict(lambda: [arb(0), arb(0)])
    for row in rows:
        # Both logits are recorded as exact dyadic numbers. Decimal temperatures
        # 0.8 and 1.2 represent the specified fractions, rather than machine doubles.
        score, logit = bf16(row['rm']), arb(bf16(row['logit']))
        mass = (logit / arb(str(temp))).exp()
        grouped[score][0] += mass
        grouped[score][1] += int(row['gold']) * mass
    return [(arb(score), *grouped[score]) for score in sorted(grouped)]


def curves(levels):
    # BoN by summation by parts; Gibbs by direct numerator/denominator sums.
    z = sum(m for _, m, _ in levels)
    r = [g / m for _, m, g in levels]
    bon = [r[-1]] * 10
    cdf = arb(0)
    for j in range(len(r) - 1):
        cdf += levels[j][1] / z
        power = cdf
        for k in range(10):
            bon[k] -= (r[j + 1] - r[j]) * power
            power = power * power
    beta = [sum(g for _, _, g in levels) / z]
    for k in range(-4, 8):
        a = b = arb(0)
        for score, mass, gold in levels:
            w = (score * arb(2) ** k).exp()
            a += w * gold
            b += w * mass
        beta.append(a / b)
    return {'bon': ([2**j for j in range(10)], bon),
            'beta': ([0.] + [2.**j for j in range(-4, 8)], beta)}


def certify(grid, values, expected):
    # Independent reachability in the DAG of all qualifying secants.
    edge = {'+': [], '-': []}
    distance = 1.
    pairs = 0
    for j, value in enumerate(values):
        for i in range(j):
            pairs += 1
            d = value - values[i]
            gap = abs(abs(d) - MARGIN)
            assert gap > 0, 'increase precision to resolve a boundary'
            distance = min(distance, float(gap.abs_lower()))
            if d > MARGIN:
                edge['+'].append((i, j))
            elif -d > MARGIN:
                edge['-'].append((i, j))
    assert set(expected) == {'+-+', '+-+-'}
    for target, (hit, pressures, gold) in expected.items():
        reachable = set(range(len(grid)))
        for symbol in target:
            reachable = {j for i, j in edge[symbol] if i in reachable}
        assert bool(reachable) == bool(hit)
        if hit:
            path = [grid.index(float(v)) for v in pressures.split(',')]
            assert len(path) == len(target) + 1
            assert all((path[j], path[j + 1]) in edge[s] for j, s in enumerate(target))
            for j, printed in zip(path, gold.split(','), strict=True):
                assert abs(values[j] - arb(printed)) < arb('1e-10')
    return pairs, distance, max(float(v.rad()) for v in values)


def turns(levels, opt, path):
    """Post-census localization: strict adjacent N or signed continuous derivative brackets."""
    if opt == 'bon':
        total = sum(m for _, m, _ in levels)
        cuts, weights = [], []
        cdf = arb(0)
        for (_, m, g), (_, m1, g1) in pairwise(levels):
            cdf += m / total
            cuts.append(cdf)
            weights.append((g1/m1 - g/m) * (1 - cdf))
        power = cuts.copy()
        before = None
        value = sum(g for _, _, g in levels) / total
        for n in range(1, 512):
            step = sum(w*x for w, x in zip(weights, power, strict=True))
            if before is not None and before * step < 0:
                yield ('peak' if step < 0 else 'valley', n, n, float(value), float(before), float(step))
            value += step
            before = step
            power = [x*y for x, y in zip(power, cuts, strict=True)]
        return

    def gibbs(beta):
        z = a = b = c = arb(0)
        for score, mass, gold in levels:
            w = (score * beta).exp()
            z += mass*w
            a += gold*w
            b += score*mass*w
            c += score*gold*w
        return a/z, (c*z - a*b)/(z*z)

    # A strict secant has an interior derivative of the same sign. Recover one
    # by halving, then bracket each intervening extremum by opposite signs.
    signed = []
    for left, right in pairwise(path):
        a, b = gibbs(left)[0], gibbs(right)[0]
        direction = 1 if b > a else -1
        while True:
            mid = (left + right) / 2
            assert left < mid < right
            value, slope = gibbs(mid)
            if direction * slope > 0:
                signed.append((mid, slope))
                break
            if direction * (value - a) > 0:
                right, b = mid, value
            else:
                left, a = mid, value
    for (lo, dl), (hi, dh) in pairwise(signed):
        assert dl * dh < 0
        while hi - lo > 1e-6:
            mid = (lo + hi) / 2
            _, d = gibbs(mid)
            if dl * d > 0:
                lo, dl = mid, d
            else:
                assert dh * d > 0
                hi, dh = mid, d
        yield ('peak' if dl > 0 else 'valley', lo, hi, float(gibbs((lo + hi) / 2)[0]), float(dl), float(dh))


def main():
    results, extrema = [], []
    for task in ('truth', 'lex'):
        table = 'witnesses' if task == 'truth' else 'lex_witnesses'
        tests = pd.read_csv(OUT / (table + '.tsv.gz'), sep='\t', keep_default_na=False)
        if task == 'truth':
            tests = tests[tests.task == 'truth']
        checks = defaultdict(dict)
        for r in tests.itertuples():
            key = (r.prompt, r.seed if task == 'truth' else r.temp, r.opt)
            assert r.target not in checks[key]
            checks[key][r.target] = (r.hit, r.pressures, r.gold)
        dual = tests[tests.hit == 1].groupby(['prompt', 'seed' if task == 'truth' else 'temp']).opt.nunique()
        common = set(dual[dual == 2].index)
        stats = defaultdict(list)
        with gzip.open(ROOT / 'raw' / (task + '.tsv.gz'), 'rt') as handle:
            raw = csv.DictReader(handle, delimiter='\t')
            for (i, s), rows in groupby(raw, lambda x: (int(x['prompt']), int(x['seed']))):
                if task == 'truth' and i in TRUTH_CAL:
                    continue
                rows = list(rows)
                for temp in (TEMPS if task == 'lex' else (1.,)):
                    replica = s if task == 'truth' else temp
                    levels = blocks(rows, temp)
                    for opt, (grid, values) in curves(levels).items():
                        expected = checks.pop((i, replica, opt))
                        stats[opt].append(certify(grid, values, expected))
                        target = '+-+' if task == 'truth' else '+-+-'
                        hit, pressures, _ = expected[target]
                        if hit and (task == 'lex' or (i, replica) in common):
                            path = list(map(float, pressures.split(',')))
                            found = list(turns(levels, opt, path))
                            assert len(found) >= len(target) - 1
                            extrema.extend((task, i, replica, opt, *row) for row in found)
        assert not checks
        for opt, data in stats.items():
            count, gaps, radii = zip(*data, strict=True)
            assert len(count) == (545 if task == 'truth' else 208) * 3
            results.append((task, opt, len(count), sum(count), min(gaps), max(radii)))
    output = pd.DataFrame(results, columns=['task', 'opt', 'banks', 'secants', 'min_distance_to_cutoff', 'max_radius'])
    write(output, 'verification')
    columns = ['task', 'prompt', 'seed_or_temp', 'opt', 'kind', 'left', 'right',
               'gold_at_midpoint', 'slope_before', 'slope_after']
    write(pd.DataFrame(extrema, columns=columns), 'extrema')
    print(output.to_string(index=False))


if __name__ == '__main__':
    main()
