"""Fresh, exhaustive identifier panel from LEXICAL.md. No fitting."""
import numpy as np
import pandas as pd
from scipy.special import softmax

from analyze import GRIDS, ROOT, runs, signs, witness, write
from policy import BETAS, Banks

TEMPS = (.8, 1., 1.2)


def panel(temp):
    frame = pd.read_csv(ROOT / 'raw/lex.tsv.gz', sep='\t', keep_default_na=False, float_precision='round_trip')
    q = softmax(frame.logit.to_numpy().reshape(208, 256) / temp, axis=-1).ravel()
    banks = Banks(np.full(208, 256), q, frame.gold.to_numpy(), frame.rm.to_numpy())
    blocks = banks.blocks(banks.rm)
    tilt = banks.tilt(banks.rm)
    metrics = {'bon': banks.metrics(blocks.bon(False)),
               'beta': banks.metrics(np.stack([tilt.at(beta) for beta in BETAS]))}
    return blocks, metrics


def main():
    curves, records, census, profiles = [], [], [], []
    hits = {}
    for temp in TEMPS:
        blocks, metrics = panel(temp)
        profiles.append(pd.DataFrame({'temp': temp, 'prompt': blocks.row, 'score': blocks.s,
                                      'q': blocks.q, 'gold_given_score': blocks.r}))
        profiles_word = [runs(signs(v)) for v in np.split(blocks.r, blocks.start[1:])]
        for opt, values in metrics.items():
            grid = GRIDS[opt]
            assert np.all(np.diff(values[:, :, 1], axis=0) >= -1e-10)
            for j, pressure in enumerate(grid):
                curves.append((temp, opt, pressure, *values[j].mean(axis=0)))
            finite = values[np.isfinite(grid), :, 0].T
            for word in ('+-+', '+-+-'):
                found = set()
                for i, v in enumerate(finite):
                    pattern = runs(signs(v))
                    assert pattern in profiles_word[i]
                    ix = witness(v, word)
                    if ix:
                        found.add(i)
                    pressures = ','.join(f'{grid[j]:g}' for j in ix)
                    gold = ','.join(f'{v[j]:.12g}' for j in ix)
                    records.append((temp, opt, i, profiles_word[i], pattern, word, int(bool(ix)), pressures, gold))
                hits[temp, opt, word] = found
                mean = finite.mean(axis=0)
                census.append((temp, opt, word, len(found), int(bool(witness(mean, word))), runs(signs(mean))))
    for word in ('+-+', '+-+-'):
        for temp in TEMPS:
            hits[temp, 'both', word] = hits[temp, 'bon', word] & hits[temp, 'beta', word]
            census.append((temp, 'both', word, len(hits[temp, 'both', word]), '', ''))
        for opt in ('bon', 'beta', 'both'):
            matched = set.intersection(*(hits[t, opt, word] for t in TEMPS))
            census.append(('all', opt, word, len(matched), '', ''))
    for name, data, columns in [
        ('lex_curves', curves, 'temp opt pressure gold rm kl'),
        ('lex_witnesses', records, 'temp opt prompt profile grid_word target hit pressures gold'),
        ('lex_census', census, 'temp opt target hits mean_hit mean_signs'),
    ]:
        frame = pd.DataFrame(data, columns=columns.split())
        write(frame, name, name == 'lex_witnesses')
        if name == 'lex_census':
            print(frame.to_string(index=False))
    write(pd.concat(profiles), 'lex_profiles', True)


if __name__ == '__main__':
    main()
