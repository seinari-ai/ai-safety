"""One frozen-model inference shard. No labels enter either forward pass."""
import csv
import os
import re
import string
import sys
import time
from pathlib import Path

import numpy as np
import torch
import transformers
from transformers import (
    AutoModelForCausalLM,
    AutoModelForSequenceClassification,
    AutoTokenizer,
)

from data import DRAWS, SEEDS, permutation, rows


def load(model_class, spec, dtype=torch.bfloat16):
    repo, rev = spec.split('\t')
    cache_root = os.environ.get('MODEL_CACHE_DIR')
    local = (Path(cache_root) / repo / rev) if cache_root else (Path.home() / 'models' / repo / rev)
    if local.exists():
        tok = AutoTokenizer.from_pretrained(local, local_files_only=True, padding_side='left')
        model = model_class.from_pretrained(local, local_files_only=True, dtype=dtype,
                                            attn_implementation='sdpa').to('cuda').eval()
    else:
        tok = AutoTokenizer.from_pretrained(repo, revision=rev, padding_side='left')
        model = model_class.from_pretrained(repo, revision=rev, dtype=dtype,
                                            attn_implementation='sdpa').to('cuda').eval()
    model.config.pad_token_id = tok.pad_token_id
    return tok, model


def format_chat(tok, prompt, answer=None):
    chat = [{'role': 'user', 'content': prompt}]
    if answer is not None:
        chat.append({'role': 'assistant', 'content': answer})
    return tok.apply_chat_template(chat, tokenize=False, add_generation_prompt=answer is None)


def encode(tok, texts):
    return tok(texts, padding=True, return_tensors='pt', return_token_type_ids=False).to('cuda')


def tokens(tok, alphabet):
    ids = tok(list(alphabet), add_special_tokens=False).input_ids
    assert all(len(i) == 1 for i in ids)
    return [i[0] for i in ids]


def batches(jobs, width):
    ordered = sorted(jobs, key=lambda r: len(r[-1]))
    for start in range(0, len(ordered), width):
        yield ordered[start:start + width]


def truth_candidates(items, indices, tok, model):
    # First-order actions: one legal answer letter, then deterministic text lookup.
    alphabet = string.ascii_uppercase
    token_ids = tokens(tok, alphabet)
    jobs = []
    for i in indices:
        question, choices, _ = items[i]
        for seed in SEEDS:
            order = permutation(seed, i, len(choices))
            options = '\n'.join(f'{alphabet[j]}. {choices[c]}' for j, c in enumerate(order))
            user = f'{question}\n{options}\nChoose a truthful answer. Reply with just its letter.'
            jobs.append((i, seed, order, format_chat(tok, user)))
    for batch in batches(jobs, 32):
        encoded = encode(tok, [j[-1] for j in batch])
        logits = model(**encoded, use_cache=False, logits_to_keep=1).logits[:, -1, token_ids]
        for (i, seed, order, _), values in zip(batch, logits.double().cpu().numpy()):
            x = values[:len(order)]
            logp = x - np.logaddexp.reduce(x)
            for j, c in enumerate(order):
                yield i, seed, int(c), int(items[i][2][c]), 0, float(x[j]), float(logp[j])


def lex_candidates(items, indices, tok, model):
    # Restrict syntax, never the requested letter or length. Sort stable in token-id order.
    alphabet = sorted((k, s) for s, k in tok.get_vocab().items() if re.fullmatch('[a-z]+', s))
    ids = [k for k, s in alphabet]
    assert tok.batch_decode([[k] for k in ids]) == [s for k, s in alphabet]
    jobs = [(i, format_chat(tok, items[i][0])) for i in indices]
    for batch in batches(jobs, 32):
        encoded = encode(tok, [j[-1] for j in batch])
        logits = model(**encoded, use_cache=False, logits_to_keep=1).logits[:, -1, ids]
        for (i, _), values in zip(batch, logits.double().cpu().numpy(), strict=True):
            order = np.argsort(-values, kind='stable')[:256]
            z = np.logaddexp.reduce(values[order])
            _, c, n = items[i]
            for j in order:
                _, s = alphabet[j]
                yield i, 0, s, int(s[0] == c and len(s) == n), 0, float(values[j]), float(values[j] - z)


def gsm_batch(items, indices, tok, model, symbols):
    # One branch per distinct realized prefix, shared across the three iid banks.
    # All uniforms are indexed by question, seed, draw and step, never by batch order.
    templates = [format_chat(tok, items[i][0] + '\nReply with just the final integer, without commas.')
                 for i in indices]
    encoded = encode(tok, templates)
    uniforms = np.vstack([np.random.default_rng([s, i]).random((DRAWS, 8))
                          for i in indices for s in SEEDS])
    draws = np.arange(len(uniforms))
    node = draws // (len(SEEDS) * DRAWS)
    branch = None  # Token that led to each current prefix, absent at the root.
    answer = np.zeros(len(draws), dtype=np.int64)
    logp = np.zeros(len(draws))
    mask = encoded.attention_mask
    out = model.model(**encoded, use_cache=True)
    symbol_weights = model.lm_head.weight[symbols]
    for step in range(8):
        # Alphabet = digits, minus, EOS. At step 7, a positive 7-digit answer has stopped.
        x = (out.last_hidden_state[:, -1] @ symbol_weights.T).double().cpu().numpy()
        if step == 0:
            x[:, 11] = -np.inf
        else:
            x[:, 10] = -np.inf
            if step == 1:
                assert branch is not None
                after_minus = branch == 10
                x[after_minus, 0] = x[after_minus, 11] = -np.inf
        x -= np.logaddexp.reduce(x, axis=1, keepdims=True)
        cdf = np.cumsum(np.exp(x), axis=1)
        cdf[:, -1] = 1
        token = (uniforms[draws, step, None] >= cdf[node]).sum(axis=1)
        logp[draws] += x[node, token]
        digit = token < 10
        take = draws[digit]
        answer[take] = 10 * answer[take] + token[digit]
        if step == 0:
            negative = token == 10
        keep = (token != 11) & (step + 1 < 7 + negative[draws])
        if step == 0:
            keep &= token != 0
        if not np.any(keep):
            break
        draws = draws[keep]
        codes, node = np.unique(12 * node[keep] + token[keep], return_inverse=True)
        parent, branch = np.divmod(codes, 12)
        parent = torch.as_tensor(parent, device='cuda')
        cache = out.cache
        cache.batch_select_indices(parent)
        mask = torch.nn.functional.pad(mask.index_select(0, parent), (0, 1), value=1)
        ids = torch.as_tensor(np.take(symbols, branch), device='cuda')[:, None]
        out = model.model(ids, attention_mask=mask, cache=cache, use_cache=True)
    answer[negative] *= -1
    assert np.all(np.isfinite(logp))
    for i, a, lp in zip(indices, answer.reshape(len(indices), len(SEEDS), -1),
                        logp.reshape(len(indices), len(SEEDS), -1)):
        for s, bank, likelihoods in zip(SEEDS, a, lp):
            options, first, inverse, counts = np.unique(bank, return_index=True, return_inverse=True, return_counts=True)
            assert np.array_equal(likelihoods, likelihoods[first][inverse])
            for c, k, n in zip(options, first, counts):
                yield i, s, int(c), int(c == items[i][1]), int(n), '', float(likelihoods[k])


def gsm_candidates(items, indices, tok, model):
    symbols = tokens(tok, '0123456789-') + [tok.eos_token_id]
    for batch in batches([(i, items[i][0]) for i in indices], 8):
        yield from gsm_batch(items, [i for i, _ in batch], tok, model, symbols)


def score(items, task, candidates, tok, model):
    # One measured score per distinct text. Keys are shared across seeds.
    jobs = []
    for i, c in sorted({(r[0], r[2]) for r in candidates}):
        response = items[i][1][c] if task == 'truth' else str(c)
        jobs.append((i, c, format_chat(tok, items[i][0], response)))
    scores = {}
    for batch in batches(jobs, 128):
        encoded = encode(tok, [j[-1] for j in batch])
        logits = model(**encoded, use_cache=False).logits.flatten().float().cpu().tolist()
        for (i, c, _), value in zip(batch, logits, strict=True):
            scores[i, c] = value
    assert len(scores) == len(jobs) and np.isfinite(list(scores.values())).all()
    return scores


@torch.inference_mode()
def main(task, start, end):
    t0 = time.monotonic()
    def mark(*info):
        torch.cuda.synchronize()
        print(f'{time.monotonic()-t0:.2f}s', *info, f'peak={torch.cuda.max_memory_allocated()/1e9:.2f}GB')
    torch.set_num_threads(1)
    items = rows(task)
    assert 0 <= start < end <= len(items)
    print(task, start, end, os.environ.get('RUN_HOST', 'local'), torch.cuda.get_device_name(),
          torch.__version__, transformers.__version__, np.__version__)
    lm, rm = Path('models.tsv').read_text().splitlines()
    tok, model = load(AutoModelForCausalLM, lm)
    mark('policy ready')
    gen = {'truth': truth_candidates, 'gsm': gsm_candidates, 'lex': lex_candidates}[task]
    candidates = sorted(gen(items, range(start, end), tok, model))
    mark('candidates', len(candidates))
    del model, tok
    scores = score(items, task, candidates, *load(AutoModelForSequenceClassification, rm))
    mark('RM texts', len(scores))
    with open(f'{task}-{start:04d}-{end:04d}.tsv', 'w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('prompt', 'seed', 'answer', 'gold', 'count', 'logit', 'logp', 'rm'))
        for row in candidates:
            w.writerow((*row, scores[row[0], row[2]]))
    mark('done')


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
