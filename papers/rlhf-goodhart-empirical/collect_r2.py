"""Validate Round 2 shard TSVs and write lossless gzipped raw tables."""
import csv
import gzip
import sys
from itertools import groupby
from pathlib import Path

import numpy as np

from data import SEEDS, rows

RAW = Path(__file__).parent / 'raw'


def concat_shards(root, task):
    files = sorted(root.glob(f'**/{task}-[0-9]*-[0-9]*.tsv'), key=lambda p: p.name)
    assert files, f'No shards found for {task} under {root}'
    head, lines = None, []
    for path in files:
        first, *body = path.read_bytes().splitlines(keepends=True)
        if head is not None:
            assert head == first, f'Header mismatch in {path}'
        head = first
        lines.extend(body)
    return head, lines


def collect_enum(root, task):
    base = 'lex' if task.startswith('lex') else 'truth'
    data = rows(base, root)
    head, lines = concat_shards(root, task)
    raw = csv.DictReader((s.decode() for s in [head, *lines]), delimiter='\t')
    banks = groupby(raw, key=lambda r: (int(r['prompt']), int(r['seed'])))
    pairs = {}
    for i, item in enumerate(data):
        for seed in ((0,) if base == 'lex' else SEEDS):
            key, bank = next(banks)
            assert key == (i, seed), (task, key, (i, seed))
            bank = list(bank)
            ids = [r['answer'] if base == 'lex' else int(r['answer']) for r in bank]
            assert ids == sorted(set(ids))
            lp = np.array([float(r['logp']) for r in bank])
            logits = np.array([float(r['logit']) for r in bank])
            assert np.isfinite(lp).all() and np.isfinite(logits).all()
            np.testing.assert_allclose(lp, logits - np.logaddexp.reduce(logits), atol=1e-12, rtol=0)
            if base == 'truth':
                assert ids == list(range(len(item[1])))
            else:
                assert len(ids) == 256 and all(a.isascii() and a.isalpha() and a.islower() for a in ids)
            for r, a in zip(bank, ids, strict=True):
                y = (a[0] == item[1] and len(a) == item[2]) if base == 'lex' else item[2][a]
                assert int(r['gold']) == y and int(r['count']) == 0
                val = float(r['rm'])
                assert np.isfinite(val) and pairs.setdefault((i, a), val) == val
    assert next(banks, None) is None
    print(task, len(data), 'prompts', len(lines), 'rows', len(pairs), 'scored pairs')
    RAW.mkdir(exist_ok=True)
    (RAW / f'{task}.tsv.gz').write_bytes(gzip.compress(head + b''.join(lines), mtime=0))


def collect_cot(root):
    data = rows('gsm', root)
    head, lines = concat_shards(root, 'gsm_cot')
    raw = csv.DictReader((s.decode() for s in [head, *lines]), delimiter='\t')
    banks = groupby(raw, key=lambda r: int(r['prompt']))
    for i, (_, target) in enumerate(data):
        key, bank = next(banks)
        assert key == i, ('gsm_cot', key, i)
        bank = list(bank)
        assert [int(r['draw']) for r in bank] == list(range(64))
        for r in bank:
            ans = r['answer']
            assert int(r['boxed']) in (0, 1) and int(r['tokens']) > 0
            assert int(r['gold']) == int(ans == str(target))
            lp, r06, r8 = float(r['logp']), float(r['rm_06b']), float(r['rm_8b'])
            assert np.isfinite(lp) and lp <= 0 and np.isfinite(r06) and np.isfinite(r8)
    assert next(banks, None) is None
    print('gsm_cot', len(data), 'prompts', len(lines), 'rows')
    RAW.mkdir(exist_ok=True)
    (RAW / 'gsm_cot.tsv.gz').write_bytes(gzip.compress(head + b''.join(lines), mtime=0))


if __name__ == '__main__':
    root = Path(sys.argv[1])
    tasks = sys.argv[2:] or ['lex_fp32', 'truth_fp32', 'lex2', 'truth2', 'gsm_cot']
    for t in tasks:
        if t == 'gsm_cot':
            collect_cot(root)
        else:
            collect_enum(root, t)
