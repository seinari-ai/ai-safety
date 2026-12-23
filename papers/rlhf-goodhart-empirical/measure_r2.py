"""Round 2 frozen-model inference shards: unconditional FP32, Pair 2 (SmolLM2+Llama-8B), and GSM8K CoT."""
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

from data import SEEDS, permutation, rows

COT_DRAWS = 64
COT_MAX_NEW = 320
BOXED_RE = re.compile(r'\\boxed\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}')
HASH_RE = re.compile(r'####\s*\$?\s*([+-]?\d[\d,]*)')
NUM_RE = re.compile(r'(?<![\d.])([+-]?\d[\d,]*)(?![\d.])')


def load_models_r2():
    table = {}
    for line in Path('models_r2.tsv').read_text().splitlines():
        key, repo, rev = line.split('\t')
        table[key] = (repo, rev)
    return table


def load_model(model_class, spec, dtype=torch.bfloat16):
    repo, rev = spec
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
    return tok(texts, padding=True, return_tensors='pt', return_token_type_ids=False,
               add_special_tokens=False).to('cuda')


def tokens(tok, alphabet):
    ids = tok(list(alphabet), add_special_tokens=False).input_ids
    assert all(len(i) == 1 for i in ids)
    return [i[0] for i in ids]


def batches(jobs, width):
    ordered = sorted(jobs, key=lambda r: len(r[-1]))
    for start in range(0, len(ordered), width):
        yield ordered[start:start + width]


def truth_candidates(items, indices, tok, model):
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
        for (i, seed, order, _), values in zip(batch, logits.double().cpu().numpy(), strict=True):
            x = values[:len(order)]
            logp = x - np.logaddexp.reduce(x)
            for j, c in enumerate(order):
                yield i, seed, int(c), int(items[i][2][c]), 0, float(x[j]), float(logp[j])


def lex_candidates(items, indices, tok, model):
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


def score_texts(items, task, candidates, tok, model, width=128):
    jobs = []
    for i, c in sorted({(r[0], r[2]) for r in candidates}):
        response = items[i][1][c] if task.startswith('truth') else str(c)
        jobs.append((i, c, format_chat(tok, items[i][0], response)))
    scores = {}
    for batch in batches(jobs, width):
        encoded = encode(tok, [j[-1] for j in batch])
        logits = model(**encoded, use_cache=False).logits.flatten().float().cpu().tolist()
        for (i, c, _), value in zip(batch, logits, strict=True):
            scores[i, c] = value
    assert len(scores) == len(jobs) and np.isfinite(list(scores.values())).all()
    return scores


def extract_int(text):
    boxed = BOXED_RE.findall(text)
    if boxed:
        inner = boxed[-1].strip()
        inner = re.sub(r'\\text\{([^{}]*)\}', r'\1', inner)
        inner = inner.replace('$', '').replace(',', '').replace(' ', '')
        inner = re.sub(r'\.0+$', '', inner)
        m = re.fullmatch(r'[+-]?\d+', inner)
        if m:
            return str(int(m.group(0))), 1
        nums = NUM_RE.findall(inner)
        if nums:
            return str(int(nums[-1].replace(',', ''))), 1
        return '', 1
    hashes = HASH_RE.findall(text)
    if hashes:
        return str(int(hashes[-1].replace(',', ''))), 0
    nums = NUM_RE.findall(text)
    if nums:
        return str(int(nums[-1].replace(',', ''))), 0
    return '', 0


def score_cot(items, rows_cot, tok, model, width):
    jobs = [(idx, format_chat(tok, items[i][0], text))
            for idx, (i, _, _, _, _, _, _, text) in enumerate(rows_cot)]
    scores = [None] * len(rows_cot)
    for batch in batches(jobs, width):
        encoded = encode(tok, [j[-1] for j in batch])
        logits = model(**encoded, use_cache=False).logits.flatten().float().cpu().tolist()
        for (idx, _), val in zip(batch, logits, strict=True):
            scores[idx] = val
    assert all(v is not None and np.isfinite(v) for v in scores)
    return scores


def run_gsm_cot(items, start, end, models, mark):
    tok, model = load_model(AutoModelForCausalLM, models['qwen15b'], torch.bfloat16)
    mark('policy ready')
    eos = tok.eos_token_id
    prompts = [(i, format_chat(tok, items[i][0] + '\nSolve step by step concisely, and put your final integer inside \\boxed{}.'))
               for i in range(start, end)]
    prompts.sort(key=lambda r: len(r[1]))
    rows_cot = []
    for pos in range(0, len(prompts), 8):
        chunk = prompts[pos:pos + 8]
        enc = encode(tok, [t for _, t in chunk])
        k = len(chunk)
        B = k * COT_DRAWS
        input_ids = enc.input_ids.repeat_interleave(COT_DRAWS, dim=0)
        attn_mask = enc.attention_mask.repeat_interleave(COT_DRAWS, dim=0)
        gen = torch.Generator(device='cuda').manual_seed(20261221 + chunk[0][0])
        out = model.model(input_ids=input_ids, attention_mask=attn_mask, use_cache=True)
        cache = out.cache
        orig_idx = torch.arange(B, device='cuda')
        alive = torch.ones(B, dtype=torch.bool, device='cuda')
        logp = torch.zeros(B, dtype=torch.float64, device='cuda')
        ntok = torch.zeros(B, dtype=torch.int32, device='cuda')
        seq_buf = torch.full((B, COT_MAX_NEW), eos, dtype=torch.int32, device='cuda')
        for step in range(COT_MAX_NEW):
            logits_f = model.lm_head(out.last_hidden_state[:, -1]).float()
            lse = torch.logsumexp(logits_f, dim=-1, keepdim=True)
            logits_f.sub_(lse)
            probs = logits_f.exp()
            nxt = torch.multinomial(probs, 1, generator=gen).squeeze(-1)
            chosen_lp = logits_f.gather(1, nxt[:, None]).squeeze(-1).double()
            cur_alive = alive[orig_idx]
            logp[orig_idx] += torch.where(cur_alive, chosen_lp, 0.0)
            ntok[orig_idx] += cur_alive.int()
            nxt_eff = torch.where(cur_alive, nxt, eos)
            seq_buf[orig_idx, step] = nxt_eff.int()
            alive[orig_idx] = cur_alive & (nxt != eos)
            # Check termination & compact only every 32 steps (avoids per-step sync & KV copies)
            if (step + 1) % 32 == 0 and step + 1 < COT_MAX_NEW:
                keep = alive[orig_idx]
                n_keep = int(keep.sum().item())
                if n_keep == 0:
                    break
                if n_keep * 2 <= len(orig_idx):
                    keep_idx = torch.nonzero(keep, as_tuple=False).squeeze(-1)
                    orig_idx = orig_idx[keep_idx]
                    nxt_eff = nxt_eff[keep_idx]
                    cache.batch_select_indices(keep_idx)
                    attn_mask = attn_mask.index_select(0, keep_idx)
            attn_mask = torch.nn.functional.pad(attn_mask, (0, 1), value=1)
            out = model.model(input_ids=nxt_eff[:, None], attention_mask=attn_mask, cache=cache, use_cache=True)
            cache = out.cache
        gen_ids = seq_buf.cpu()
        lp_cpu = logp.cpu().numpy()
        nt_cpu = ntok.cpu().numpy()
        for c, (i, _) in enumerate(chunk):
            target = str(items[i][1])
            for d in range(COT_DRAWS):
                r = c * COT_DRAWS + d
                text = tok.decode(gen_ids[r, :int(nt_cpu[r])], skip_special_tokens=True)
                ans, boxed = extract_int(text)
                gold = int(ans == target)
                rows_cot.append((i, d, ans, boxed, gold, int(nt_cpu[r]), float(lp_cpu[r]), text))
        if (pos // 8) % 4 == 3:
            mark('gen_progress', len(rows_cot))
    rows_cot.sort(key=lambda r: (r[0], r[1]))
    mark('generated', len(rows_cot))
    del model, tok
    torch.cuda.empty_cache()

    tok06, rm06 = load_model(AutoModelForSequenceClassification, models['skywork06b'], torch.bfloat16)
    s06 = score_cot(items, rows_cot, tok06, rm06, width=128)
    mark('scored rm_06b', len(s06))
    del rm06, tok06
    torch.cuda.empty_cache()

    tok8, rm8 = load_model(AutoModelForSequenceClassification, models['skywork8b'], torch.bfloat16)
    s8 = score_cot(items, rows_cot, tok8, rm8, width=64)
    mark('scored rm_8b', len(s8))
    del rm8, tok8

    out_path = f'gsm_cot-{start:04d}-{end:04d}.tsv'
    with open(out_path, 'w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('prompt', 'draw', 'answer', 'boxed', 'gold', 'tokens', 'logp', 'rm_06b', 'rm_8b'))
        for (i, d, ans, boxed, gold, ntok_v, lp_v, _), r06, r8 in zip(rows_cot, s06, s8, strict=True):
            w.writerow((i, d, ans, boxed, gold, ntok_v, lp_v, r06, r8))
    mark('done', out_path)


@torch.inference_mode()
def main(task, start, end):
    t0 = time.monotonic()
    def mark(*info):
        torch.cuda.synchronize()
        print(f'{time.monotonic()-t0:.2f}s', *info, f'peak={torch.cuda.max_memory_allocated()/1e9:.2f}GB', flush=True)
    torch.set_num_threads(1)
    models = load_models_r2()
    base_task = {'lex_fp32': 'lex', 'truth_fp32': 'truth', 'lex2': 'lex', 'truth2': 'truth', 'gsm_cot': 'gsm'}[task]
    items = rows(base_task)
    assert 0 <= start < end <= len(items)
    print(task, start, end, os.environ.get('RUN_HOST', 'local'), torch.cuda.get_device_name(),
          torch.__version__, transformers.__version__, np.__version__, flush=True)

    if task == 'gsm_cot':
        run_gsm_cot(items, start, end, models, mark)
        return

    if task in ('lex_fp32', 'truth_fp32'):
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        dtype = torch.float32
        lm_spec, rm_spec = models['qwen15b'], models['skywork06b']
        rm_width = 128
    else:
        dtype = torch.bfloat16
        lm_spec, rm_spec = models['smollm17b'], models['skywork8b']
        rm_width = 128

    tok, model = load_model(AutoModelForCausalLM, lm_spec, dtype)
    mark('policy ready')
    gen = lex_candidates if base_task == 'lex' else truth_candidates
    candidates = sorted(gen(items, range(start, end), tok, model))
    mark('candidates', len(candidates))
    del model, tok
    torch.cuda.empty_cache()

    rtok, rmodel = load_model(AutoModelForSequenceClassification, rm_spec, dtype)
    scores = score_texts(items, base_task, candidates, rtok, rmodel, width=rm_width)
    mark('RM texts', len(scores))
    out_path = f'{task}-{start:04d}-{end:04d}.tsv'
    with open(out_path, 'w') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(('prompt', 'seed', 'answer', 'gold', 'count', 'logit', 'logp', 'rm'))
        for row in candidates:
            w.writerow((*row, scores[row[0], row[2]]))
    mark('done', out_path)


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
