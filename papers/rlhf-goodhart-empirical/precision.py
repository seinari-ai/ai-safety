"""Post-census FP32 reconstruction on fixed BF16 support; see PRECISION.md."""
import csv
import gzip
import sys
import time
from pathlib import Path

import numpy as np

from data import rows

ROOT = Path(__file__).resolve().parent


def selected(path, task):
    table = 'lex_witnesses' if task == 'lex' else 'witnesses'
    with gzip.open(path / (table + '.tsv.gz'), 'rt') as f:
        return [r for r in csv.DictReader(f, delimiter='\t')
                if r.get('task', 'lex') == task and r['hit'] == '1']


def measure():
    import torch
    from transformers import AutoModelForCausalLM, AutoModelForSequenceClassification

    from measure import encode, format_chat, load, score, tokens, truth_candidates

    torch.set_num_threads(1)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    start = time.monotonic()
    lm, rm = Path('models.tsv').read_text().splitlines()
    tok, model = load(AutoModelForCausalLM, lm, torch.float32)
    tasks = {}
    with torch.inference_mode():
        for task in ('truth', 'lex'):
            jobs = sorted({int(r['prompt']) for r in selected(Path('.'), task)})
            items = rows(task)
            if task == 'truth':
                candidates = list(truth_candidates(items, jobs, tok, model))
            else:
                with gzip.open('lex.tsv.gz', 'rt') as f:
                    support = {i: [] for i in jobs}
                    for row in csv.DictReader(f, delimiter='\t'):
                        if (i := int(row['prompt'])) in support:
                            support[i].append(row['answer'])
                inp = encode(tok, [format_chat(tok, items[i][0]) for i in jobs])
                out = model(**inp, use_cache=False, logits_to_keep=1).logits[:, -1]
                candidates = []
                for vec, i in zip(out, jobs, strict=True):
                    xs = vec[tokens(tok, support[i])].double().cpu().numpy()
                    assert len(xs) == 256
                    candidates.extend((i, 0, a, None, None, float(x), None) for a, x in zip(support[i], xs, strict=True))
            tasks[task] = items, sorted(candidates)
            print('FP32 policy', task, len(jobs), len(candidates), time.monotonic()-start)
        del tok, model
        tok, model = load(AutoModelForSequenceClassification, rm, torch.float32)
        with open('precision.tsv', 'w') as f:
            writer = csv.writer(f, delimiter='\t', lineterminator='\n')
            writer.writerow(('task', 'prompt', 'seed', 'answer', 'logit32', 'rm32'))
            for task, (items, candidates) in tasks.items():
                scores = score(items, task, candidates, tok, model)
                for i, s, a, _, _, x, _ in candidates:
                    writer.writerow((task, i, s, a, x, scores[i, a]))
                print('FP32 reward', task, len(scores), time.monotonic()-start)
    print('elapsed_s', time.monotonic()-start, 'peak_GB', torch.cuda.max_memory_allocated()/1e9)


def evaluate():
    import pandas as pd
    from scipy.special import softmax

    from analyze import GRIDS, OUT, witness, write
    from policy import Banks

    replay = pd.read_csv(ROOT / 'raw/precision.tsv.gz', sep='\t', dtype={'answer': str},
                         float_precision='round_trip', keep_default_na=False)
    records = []
    for task in ('truth', 'lex'):
        primary = pd.read_csv(ROOT / f'raw/{task}.tsv.gz', sep='\t', dtype={'answer': str},
                              float_precision='round_trip', keep_default_na=False)
        hits = selected(OUT, task)
        primary = primary[primary.prompt.isin({int(r['prompt']) for r in hits})]
        fresh = replay[replay.task == task]
        joined = primary.merge(fresh, on=['prompt', 'seed', 'answer'], how='outer', validate='1:1')
        assert len(primary) == len(joined) == len(fresh) and not joined.isna().any().any()
        for r in hits:
            i, seed, temp = int(r['prompt']), int(r.get('seed', 0)), float(r.get('temp', 1.))
            data = joined[(joined.prompt == i) & (joined.seed == seed)]
            grid = GRIDS[r['opt']]
            grid = grid[np.isfinite(grid)]
            orig = [list(grid).index(float(x)) for x in r['pressures'].split(',')]
            for name, logits, scores in [('bf16', 'logit', 'rm'), ('policy32', 'logit32', 'rm'),
                                         ('rm32', 'logit', 'rm32'), ('both32', 'logit32', 'rm32')]:
                q, f = softmax(data[logits].to_numpy() / temp), data[scores].to_numpy()
                b = Banks([len(q)], q, data.gold.to_numpy(), f)
                if r['opt'] == 'bon':
                    p = b.blocks(f).bon(False)
                else:
                    t = b.tilt(f)
                    p = np.stack([t.at(beta) for beta in grid])
                value = p @ b.gold
                same, any_grid = bool(witness(value[orig], r['target'])), bool(witness(value, r['target']))
                assert name != 'bf16' or (same and any_grid)
                records.append((task, i, seed, temp, r['opt'], r['target'], name, int(same), int(any_grid)))
    data = pd.DataFrame(records, columns=['task', 'prompt', 'seed', 'temp', 'opt', 'target', 'mode', 'fixed', 'grid'])
    write(data, 'precision')
    print(data.groupby(['task', 'opt', 'target', 'mode'])[['fixed', 'grid']].sum().to_string())


if __name__ == '__main__':
    if len(sys.argv) == 2 and sys.argv[1] == 'measure':
        measure()
    else:
        evaluate()
