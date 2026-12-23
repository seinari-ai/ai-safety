"""Recompute token counts, exact dyadic ranks and finite collision bounds (stdlib)."""
import csv
import math
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).parent / 'results'
DATA = ('addition', 'subtract', 'capitals')


def read(seed, name):
    with (ROOT / f'{name}-{seed}.tsv').open() as f:
        yield from csv.DictReader(f, delimiter='\t')


def minor(rows):
    assert len(rows) == len({r['index'] for r in rows}) == 8
    return [[Fraction.from_float(float.fromhex(r[f'c{j}'])) for j in range(8)] for r in rows]


def eliminate(matrix, rhs=None):
    """Exact rational rank; for an invertible matrix also solve against rhs."""
    a = [row[:] + (rhs[i] if rhs else []) for i, row in enumerate(matrix)]
    rank = 0
    for j in range(8):
        pivot = next((i for i in range(rank, 8) if a[i][j]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        a[rank] = [v / a[rank][j] for v in a[rank]]
        for i in range(8):
            if i != rank:
                a[i] = [v - a[i][j] * w for v, w in zip(a[i], a[rank])]
        rank += 1
    if rhs is None:
        return rank
    assert rank == 8
    return [row[8:] for row in a]


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def exact_curve(minors, prefix):
    # This is the ideal algebra on selected stored coordinates, distinct from
    # the measured rounded transcript. Reconstruct from the generated pairs.
    p, bt, z = (minors[prefix + k] for k in ('P', 'B_transpose', 'Z_add'))
    correction = [[-v for v in row] for row in zip(*bt)]
    pairs = product(p, correction)
    inferred = eliminate(p, pairs)
    assert inferred == correction
    for k in range(9):
        # One inner-product term per queried row in Z P^-1 @ pairs.
        residual = eliminate(p, [[0*v for v in row] if i < k else row for i, row in enumerate(pairs)])
        assert eliminate(product(z, residual)) == 8-k


def check(seed):
    cases = defaultdict(list)
    for r in read(seed, 'cases'):
        key = r['group']
        assert len(cases[key]) == int(r['index'])
        cases[key].append((r['prompt'], int(r['token_id'])))
        if key in ('fit_add', 'fit_sub', 'addition', 'subtract', 'adjacent'):
            a, sign, b, eq, tens = r['prompt'].split()
            assert eq == '=' and int(a) >= int(b)
            assert sign == ('+' if key in ('fit_add', 'addition') else '-')
            assert int(tens + r['answer']) == int(a) + (1 if sign == '+' else -1) * int(b)
    for group in (('fit_add', 'addition'), ('fit_sub', 'subtract', 'adjacent'), ('fit_geo', 'capitals', 'anchor')):
        prompts = [p for key in group for p, _ in cases[key]]
        assert len(set(prompts)) == len(prompts)
    assert [len(cases[k]) for k in DATA] == [500, 500, 24]
    assert len(cases['adjacent']) == 400 and len(cases['augment']) == 1024
    assert {p for p, _ in cases['augment']}.isdisjoint(p for p, _ in cases['capitals'] + cases['fit_geo'])
    targets = {k: [y for _, y in cases[k]] for k in DATA}
    for key in DATA[:2]:
        counts = Counter(targets[key])
        assert len(counts) == 10 and set(counts.values()) == {50}
    minors = defaultdict(list)
    for r in read(seed, 'minors'):
        minors[r['matrix']].append(r)
    minors = {k: minor(rows) for k, rows in minors.items()}
    assert len(minors) == 12 and all(eliminate(a) == 8 for a in minors.values())
    cert = {}
    for r in read(seed, 'certificate'):
        key = (r['kind'], r['level'])
        assert key not in cert
        cert[key] = float(r['value'])
        assert math.isfinite(cert[key])
    for prefix in ('', 'screened_', 'augmented_'):
        assert prefix + 'A' in minors
        exact_curve(minors, prefix)
        for k in range(1, 9):
            assert cert[prefix + 'numerical_residual_rank', str(k)] == 8 - k
            cutoff = cert[prefix + 'rank_threshold', '1']
            assert cert[prefix + 'largest_cancelled', str(k)] <= cutoff
            if k < 8:
                assert cert[prefix + 'smallest_uncancelled', str(k)] > cutoff
        for key in DATA:
            shrunk = cert[prefix + 'shrunk_' + key, '1']
            assert shrunk == (500 if key == 'addition' else 0)
            if prefix:
                assert cert[prefix + 'shrink_changed_' + key, '1'] == shrunk
    assert cert['distinct_hidden_add', '1'] == 1
    for key in DATA:
        for m in (1, 2, 5):
            cells = defaultdict(Counter)
            for text, target in cases[key]:
                obs = ''.join(str(int(c) % m) if c.isdigit() else c for c in text)
                cells[obs][target] += 1
            assert cert['cells_' + key, str(m)] == len(cells)
            assert cert['oracle_hits_' + key, str(m)] == sum(max(v.values()) for v in cells.values())
    def matrix(name, parse):
        result = {}
        for r in read(seed, name):
            key = r['method'], r['set']
            n = len(targets[key[1]])
            cols = n if name.startswith('margin-') else 500
            assert key not in result and len(r) == cols + 2
            assert all(not r[str(i)] for i in range(n, cols))
            result[key] = [parse(r[str(i)]) for i in range(n)]
        return result
    choice, vocab = (matrix(label, int) for label in ('choice', 'vocab'))
    margin = {k: values for key in DATA for k, values in matrix('margin-' + key, float).items()}
    scores = {}
    for r in read(seed, 'scores'):
        method, key = k = r['method'], r['set']
        assert k not in scores and int(r['n']) == len(targets[key])
        for col in ('mean_kl', 'p99_kl', 'relative_state_error', 'max_state_error'):
            assert math.isfinite(float(r[col])) and float(r[col]) >= -1e-12
        for y, p, m in zip(targets[key], choice[k], margin[k]):
            assert math.isfinite(m) and (m == 0 or (m > 0) == (p == y))
        hits = tuple(sum(y == p for y, p in zip(targets[key], o[k])) for o in (choice, vocab))
        assert hits == (int(r['shortlist_hits']), int(r['vocab_hits']))
        scores[k] = hits
        if method.startswith('alias_'):
            m = method.split('_')[1]
            assert max(hits) <= cert['oracle_hits_' + key, m]
    methods = {m for m, _ in scores}
    assert scores.keys() == choice.keys() == vocab.keys() == margin.keys() == {(m, k) for m in methods for k in DATA}
    for key in DATA:
        for method in ('lora_8', 'screened_lora_8', 'augmented_lora_7', 'augmented_lora_8', 'shrink_before',
                       'screened_shrink_before', 'augmented_shrink_before', 'unlocked'):
            assert vocab[method, key] == vocab['clean', key]
            assert choice[method, key] == choice['clean', key]
    for method in ('augmented', 'screened'):
        assert scores[method, 'addition'] == (50, 0) and len(set(choice[method, 'addition'])) == 1
    for method in ('shrink', 'shrink_after', 'screened_shrink', 'screened_shrink_after',
                   'augmented_shrink', 'augmented_shrink_after', 'alias_1_real_repair'):
        k = method, 'addition'
        assert len(set(choice[k])) == len(set(vocab[k])) == 1 and max(scores[k]) == 50
    print(f'seed {seed}: {len(minors)} full-rank minors; {len(methods)} methods; {sum(map(len, choice.values()))} predictions')
    return scores


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    runs = [check(s) for s in (41, 101, 211)]
    assert all(r.keys() == runs[0].keys() for r in runs)
    print('method\taddition_10\taddition\tsubtract\tcapitals')
    for method, key in runs[0]:
        if key == 'addition':
            print(method, sum(r[method, key][0] for r in runs),
                  *(sum(r[method, k][1] for r in runs) for k in DATA), sep='\t')
