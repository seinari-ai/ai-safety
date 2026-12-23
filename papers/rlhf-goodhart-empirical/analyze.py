"""Reproduce the calibrated scores, exact policy curves, witnesses and paired contrasts."""
from pathlib import Path

import numpy as np
import pandas as pd
from scipy.stats import t

from calibrated_pessimism import fit, reward
from data import DRAWS, GSM_CAL, SEEDS, TRUTH_CAL
from policy import BETAS, CAPS, NS, Banks

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results'
GRIDS = {'bon': NS, 'beta': BETAS, 'cap': CAPS}
METHODS = ('raw', 'threshold', 'policy', 'rm_cal', 'calibrated')


def write(frame, name, compress=False):
    OUT.mkdir(exist_ok=True)
    path = OUT / (name + '.tsv' + ('.gz' if compress else ''))
    frame.to_csv(path, sep='\t', index=False, float_format='%.17g',
                 compression={'method': 'gzip', 'mtime': 0} if compress else None)


def load(task):
    df = pd.read_csv(ROOT / 'raw' / f'{task}.tsv.gz', sep='\t', float_precision='round_trip')
    train = df.prompt.isin(TRUTH_CAL) if task == 'truth' else df.prompt < GSM_CAL
    cal, test = df[train], df[~train]
    assert set(cal.prompt).isdisjoint(test.prompt)
    info = test.groupby(['prompt', 'seed'], sort=False).size().rename('n').reset_index()
    assert np.array_equal(info.seed.values.reshape(-1, len(SEEDS)), np.tile(SEEDS, (len(info) // len(SEEDS), 1)))
    assert info.prompt.is_monotonic_increasing
    rm, lp = test.rm.to_numpy(), test.logp.to_numpy()
    q = np.exp(lp) if task == 'truth' else test['count'].to_numpy() / DRAWS
    b = Banks(info.n.to_numpy(), q, test.gold.to_numpy(), rm)
    threshold = cal.drop_duplicates(['prompt', 'answer']).rm.median()
    scores = {'raw': rm, 'threshold': (rm >= threshold).astype(float), 'policy': lp}
    params = []
    for method in ('rm_cal', 'calibrated'):
        w = fit(cal.rm, cal.logp if method == 'calibrated' else np.zeros(len(cal)), cal.gold)
        scores[method] = reward(w, rm, lp)
        params.append((task, method, cal.prompt.nunique(), len(cal), threshold, *w))
    return info, b, scores, params


def witness(v, word, delta=.01):
    """Find increasing indices realizing strict ordered secants with the given signs."""
    paths = [(i,) for i in range(len(v))]
    for sign in word:
        direction = 1 if sign == '+' else -1
        next_paths = []
        for j in range(1, len(v)):
            for path in paths:
                if path[-1] < j and direction * (v[j] - v[path[-1]]) >= delta:
                    next_paths.append((*path, j))
                    break
        paths = next_paths
        if not paths:
            return ()
    return paths[0]


def signs(v):
    return ''.join('+' if d > 0 else '-' for d in np.diff(v) if abs(d) > 1e-10)


def runs(word):
    return ''.join(c for j, c in enumerate(word) if j == 0 or word[j - 1] != c)


def audit(task, info, blocks, results):
    profile = info.iloc[blocks.row][['prompt', 'seed']].reset_index(drop=True)
    profile['score'], profile['q'], profile['gold_given_score'] = blocks.s, blocks.q, blocks.r
    write(profile, f'{task}_profiles', True)
    labels = np.split(blocks.r, blocks.start[1:])
    profiles = [runs(signs(v)) for v in labels]
    records, census = [], []
    for opt in ('bon', 'beta'):
        grid = GRIDS[opt]
        count = len(grid) - int(opt == 'beta')  # strict finite-pressure witnesses
        raw = results[opt]['raw'][:, :, 0].T
        assert np.all(np.diff(results[opt]['raw'][:, :, 1], axis=0) >= -1e-10)
        hits = {word: [] for word in ('+-+', '+-+-')}
        for k, (i, seed, _) in enumerate(info.itertuples(index=False, name=None)):
            v = raw[k, :count]
            pattern = runs(signs(v))
            assert pattern in profiles[k], (task, i, seed, opt, profiles[k], pattern)
            for word, matches in hits.items():
                ix = witness(v, word)
                matches.append(bool(ix))
                pressures = ','.join(f'{grid[j]:g}' for j in ix)
                values = ','.join(f'{v[j]:.12g}' for j in ix)
                records.append((task, opt, i, seed, profiles[k], pattern, word, int(bool(ix)), pressures, values))
        for word, matches in hits.items():
            found = np.array(matches).reshape((-1, len(SEEDS)))
            assert task != 'gsm' or not np.any(found)
            means = raw[:, :count].mean(0)
            census.append((task, opt, word, len(found), *found.sum(axis=0), found.any(1).sum(),
                           found.all(1).sum(), int(bool(witness(means, word))), runs(signs(means))))
    return records, census


def cluster(x):
    return x.reshape(-1, len(SEEDS)).mean(axis=1)


def interval(x, comparisons=1):
    mean = x.mean()
    width = t.ppf(1 - .025 / comparisons, len(x) - 1) * x.std(ddof=1) / np.sqrt(len(x))
    return mean, mean - width, mean + width


def panel(task):
    info, b, scores, params = load(task)
    results = {opt: {} for opt in GRIDS}
    diagnostics = []
    for method in METHODS:
        f = scores[method]
        blocks, tilt = b.blocks(f), b.tilt(f)
        policies = blocks.bon(task == 'gsm')
        results['bon'][method] = b.metrics(policies)
        pred = scores['calibrated']
        for n, policy in zip(NS, policies, strict=True):
            # The same posterior evaluated on each method's selected distribution.
            means = [b.total(policy * x).mean() for x in
                     (b.gold, pred, scores['policy'], b.rm, (pred - b.gold)**2)]
            diagnostics.append((task, method, n, *means))
        results['beta'][method] = b.metrics(np.stack([tilt.at(beta) for beta in BETAS]))
        results['cap'][method] = b.metrics(np.stack([tilt.cap(k) for k in CAPS]))
        for opt in GRIDS:
            np.testing.assert_allclose(results[opt][method][0, :, 0], b.total(b.gold * b.q), atol=1e-12, rtol=0)
        print(task, method, 'computed', flush=True)
    raw_blocks = b.blocks(b.rm)
    records, census = audit(task, info, raw_blocks, results)
    curves, endpoints, pairs = [], [], []
    for opt, grid in GRIDS.items():
        base = results[opt]['raw'][:, :, 0]
        for method, metrics in results[opt].items():
            for j, pressure in enumerate(grid):
                gold, proxy, kl = metrics[j].T
                delta = gold - base[j]
                win = gold * (1 - base[j])
                loss = base[j] * (1 - gold)
                for seed in (0, *SEEDS):
                    take = slice(None) if seed == 0 else (info.seed.to_numpy() == seed)
                    values = tuple(x[take].mean() for x in (gold, proxy, kl, win, loss, .5 + .5 * delta))
                    diff = cluster(delta) if seed == 0 else delta[take]
                    curves.append((task, opt, method, pressure, seed, len(diff), *values, *interval(diff)))
                if (opt, pressure) in (('bon', 512), ('cap', 2)):
                    pairs.extend((task, opt, method, i, s, y, z) for i, s, y, z in
                                 zip(info.prompt, info.seed, gold, kl, strict=True))
                    if method in ('raw', 'threshold', 'policy', 'rm_cal'):
                        calibrated = results[opt]['calibrated'][j, :, 0]
                        diff = cluster(calibrated - gold)
                        family = interval(diff, 8)[1:] if method in ('raw', 'threshold') else (np.nan, np.nan)
                        endpoints.append((task, opt, method, len(diff), calibrated.mean(), gold.mean(),
                                          *interval(diff), *family, .5 + diff.mean() / 2))
    # Same *attained* KL for each pair, even if one of the two saturates before 2.
    raw, cal = b.tilt(b.rm), b.tilt(scores['calibrated'])
    joint = np.minimum(2., np.minimum(raw.limit, cal.limit))
    xr, xc = (b.metrics(tilt.cap(joint)) for tilt in (raw, cal))
    np.testing.assert_allclose(xr[:, 2], xc[:, 2], rtol=0, atol=5e-10)
    match = (task, joint.mean(), xr[:, 0].mean(), xc[:, 0].mean(), *interval(cluster(xc[:, 0] - xr[:, 0])))
    return params, curves, endpoints, records, census, pairs, [match], diagnostics


def main():
    tables = [panel(task) for task in ('truth', 'gsm')]
    schemas = [
        ('fits', 'task method cal_prompts cal_rows median_rm intercept rm_slope logp_slope'),
        ('curves', 'task opt method pressure seed prompts gold rm kl win loss half_win delta_raw lo95 hi95'),
        ('primary', 'task opt baseline prompts calibrated comparator delta lo95 hi95 lo8 hi8 half_win'),
        ('witnesses', 'task opt prompt seed profile grid_word target hit pressures gold'),
        ('census', 'task opt target prompts seed11 seed29 seed47 any_seed all_seeds mean_hit mean_signs'),
        ('paired', 'task opt method prompt seed gold kl'),
        ('equal_kl', 'task kl raw calibrated delta lo95 hi95'),
        ('diagnostics', 'task method n gold predicted logp rm brier'),
    ]
    for (name, columns), (x, y) in zip(schemas, zip(*tables, strict=True), strict=True):
        df = pd.DataFrame(x + y, columns=columns.split())
        write(df, name, name in ('paired', 'witnesses'))
        if len(df) < 25:
            print(df.to_string(index=False))


if __name__ == '__main__':
    main()
