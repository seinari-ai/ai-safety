"""Check the complete bank against the released datasets and write lossless row tables."""
import csv
import gzip
import sys
from itertools import groupby
from pathlib import Path

import numpy as np

from data import DRAWS, SEEDS, rows

RAW = Path(__file__).parent / 'raw'


def collect(root, task):
    data = rows(task, root)
    files = sorted(root.glob(f'{task}-[0-9]*-[0-9]*.tsv'))
    head, lines = None, []
    for path in files:
        first, *body = path.read_bytes().splitlines(keepends=True)
        if head is not None:
            assert head == first
        head = first
        lines.extend(body)
    raw = csv.DictReader((s.decode() for s in [head, *lines]), delimiter='\t')
    banks = groupby(raw, key=lambda r: (int(r['prompt']), int(r['seed'])))
    pairs = {}
    for i, item in enumerate(data):
        for seed in ((0,) if task == 'lex' else SEEDS):
            key, bank = next(banks)
            assert key == (i, seed)
            bank = list(bank)
            ids = [r['answer'] if task == 'lex' else int(r['answer']) for r in bank]
            assert ids == sorted(set(ids))
            lp = np.array([float(r['logp']) for r in bank])
            assert np.isfinite(lp).all() and np.exp(lp).sum() <= 1 + 1e-12
            if task in ('truth', 'lex'):
                logits = np.array([float(r['logit']) for r in bank])
                np.testing.assert_allclose(lp, logits - np.logaddexp.reduce(logits), atol=1e-12, rtol=0)
                if task == 'truth':
                    assert ids == list(range(len(item[1])))
                else:
                    assert len(ids) == 256 and all(a.isascii() and a.isalpha() and a.islower() for a in ids)
            else:
                assert sum(int(r['count']) for r in bank) == DRAWS
            for r, a in zip(bank, ids, strict=True):
                if task == 'lex':
                    y = a[0] == item[1] and len(a) == item[2]
                else:
                    y = item[2][a] if task == 'truth' else int(a == item[1])
                assert int(r['gold']) == y
                assert (int(r['count']) == 0 if task != 'gsm' else int(r['count']) > 0 and abs(a) < 10**7)
                value = (float(r['rm']), float(r['logp']) if task == 'gsm' else None)
                assert np.isfinite(value[0]) and pairs.setdefault((i, a), value) == value
    assert next(banks, None) is None
    print(task, len(data), 'prompts', len(lines), 'candidate rows', len(pairs), 'scored pairs')
    RAW.mkdir(exist_ok=True)
    (RAW / f'{task}.tsv.gz').write_bytes(gzip.compress(head + b''.join(lines), mtime=0))


if __name__ == '__main__':
    for name in ('truth', 'gsm', 'lex'):
        collect(Path(sys.argv[1]), name)
