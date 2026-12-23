"""Independent 192-bit Arb check of every Round 2 enumerated finite-grid secant."""
import csv
import gzip
from collections import defaultdict
from itertools import groupby

import pandas as pd
from flint import arb, ctx

from analyze import OUT, ROOT, write
from data import TRUTH_CAL
from lexical import TEMPS
from verify import certify, curves, turns

ctx.prec = 192


def dyadic(text, max_bits):
    value = float(text)
    assert repr(value) == text
    numerator, _ = value.as_integer_ratio()
    odd = abs(numerator)
    while odd and odd % 2 == 0:
        odd //= 2
    assert odd.bit_length() <= max_bits and arb(value).is_exact()
    return value


def blocks_dyadic(rows, temp, max_bits):
    grouped = defaultdict(lambda: [arb(0), arb(0)])
    for row in rows:
        score, logit = dyadic(row['rm'], max_bits), arb(dyadic(row['logit'], max_bits))
        mass = (logit / arb(str(temp))).exp()
        grouped[score][0] += mass
        grouped[score][1] += int(row['gold']) * mass
    return [(arb(score), *grouped[score]) for score in sorted(grouped)]


def main():
    # Expects r2_enum_witnesses.tsv.gz produced by analyze_r2.py
    tests = pd.read_csv(OUT / 'r2_enum_witnesses.tsv.gz', sep='\t', keep_default_na=False)
    results, extrema = [], []
    specs = [
        ('lex_fp32', 'lex', 24),
        ('truth_fp32', 'truth', 24),
        ('lex2', 'lex', 8),
        ('truth2', 'truth', 8),
    ]
    for task, kind, max_bits in specs:
        sub = tests[tests.task == task]
        checks = defaultdict(dict)
        for r in sub.itertuples():
            key = (r.prompt, r.replica, r.opt)
            assert r.target not in checks[key]
            checks[key][r.target] = (r.hit, r.pressures, r.gold)
        stats = defaultdict(list)
        with gzip.open(ROOT / 'raw' / f'{task}.tsv.gz', 'rt') as handle:
            raw = csv.DictReader(handle, delimiter='\t')
            for (i, s), rows in groupby(raw, lambda x: (int(x['prompt']), int(x['seed']))):
                if kind == 'truth' and i in TRUTH_CAL:
                    continue
                rows = list(rows)
                for temp in (TEMPS if kind == 'lex' else (1.,)):
                    replica = float(s if kind == 'truth' else temp)
                    levels = blocks_dyadic(rows, temp, max_bits)
                    for opt, (grid, values) in curves(levels).items():
                        expected = checks.pop((i, replica, opt))
                        stats[opt].append(certify(grid, values, expected))
                        if kind == 'lex':
                            hit, pressures, _ = expected['+-+-']
                            if hit:
                                path = list(map(float, pressures.split(',')))
                                found = list(turns(levels, opt, path))
                                assert len(found) >= 3
                                extrema.extend((task, i, replica, opt, *row) for row in found)
        assert not checks, f'Unchecked entries for {task}: {len(checks)}'
        for opt, data in stats.items():
            count, gaps, radii = zip(*data, strict=True)
            assert len(count) == (545 if kind == 'truth' else 208) * 3
            results.append((task, opt, max_bits, len(count), sum(count), min(gaps), max(radii)))
    output = pd.DataFrame(
        results,
        columns=['task', 'opt', 'sig_bits', 'banks', 'secants', 'min_distance_to_cutoff', 'max_radius'],
    )
    write(output, 'r2_verification')
    columns = ['task', 'prompt', 'seed_or_temp', 'opt', 'kind', 'left', 'right',
               'gold_at_midpoint', 'slope_before', 'slope_after']
    write(pd.DataFrame(extrema, columns=columns), 'r2_extrema')
    print(output.to_string(index=False))


if __name__ == '__main__':
    main()
