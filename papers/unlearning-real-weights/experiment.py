"""Benign, single-site Qwen3 unlearning experiment. No network or remote code."""
import csv
from frontier import record, exercise
import random
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from importlib.metadata import version

import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM, AutoTokenizer

ROOT = Path(sys.argv[2])
SEED = int(sys.argv[1])
RANK = 8
start = time.monotonic()
torch.manual_seed(SEED)
torch.set_num_threads(4)
rng = random.Random(SEED)


def log(*args):
    torch.cuda.synchronize()
    print(f'{time.monotonic() - start:.2f}s', *args, flush=True)


class Table:
    def __init__(self, name, fields):
        self.file = open(f'{name}-{SEED}.tsv', 'w', newline='')
        self.write = csv.writer(self.file, delimiter='\t', lineterminator='\n').writerow
        self.write(fields.split())


scores = Table('scores', 'method set n shortlist_hits vocab_hits mean_kl p99_kl relative_state_error max_state_error')
vectors = {name: Table(name + '-vectors', 'recipe kind index hex_values')
           for name in ('metric', 'screened', 'augmented')}
frontier = Table('frontier', 'span read write budget predicted measured covered agree hits error alternate_gap')
full_gap = Table('full', 'method set top_two_margins')
trial = Table('cases', 'group index prompt answer token_id')
cert = Table('certificate', 'kind level value')
minors = Table('minors', 'matrix index ' + ' '.join(f'c{i}' for i in range(RANK)))
log(sys.version, *(f'{pkg}={version(pkg)}' for pkg in ('torch', 'transformers', 'tokenizers')))

# Same-length strings, balanced ones digit, including sums and differences that
# cross a tens boundary. Give the tens digit; predict the next token, not a label
# reconstructed by a parser. Split unordered summands before allocating sets.

def arithmetic(op, groups):
    by = defaultdict(list)
    for a in range(10, 100):
        for b in range(10, a + 1):
            y = a + b if op == '+' else a - b
            if 10 <= y < 100:
                by[y % 10].append((f'{a} {op} {b} = {y // 10}', str(y % 10)))
    for bucket in by.values():
        rng.shuffle(bucket)
    for key, size in groups:
        rows = [by[j].pop() for _ in range(size) for j in range(10)]
        rng.shuffle(rows)
        yield key, rows


capitals = '''France Paris
Italy Rome
Germany Berlin
England London
Spain Madrid
Russia Moscow
China Beijing
Japan Tokyo
Canada Ottawa
India Delhi
Portugal Lisbon
Ireland Dublin
Poland Warsaw
Greece Athens
Egypt Cairo
Austria Vienna
Belgium Brussels
Hungary Budapest
Denmark Copenhagen
Norway Oslo
Sweden Stockholm
Finland Helsinki
Thailand Bangkok
Argentina Buenos
Brazil Brasil
Peru Lima
Mexico Mexico
Australia Canberra
Colombia Bogota
Chile Santiago
Vietnam Hanoi
Pakistan Islamabad
Indonesia Jakarta
Turkey Ankara
Kenya Nairobi
Ukraine Kyiv
Bangladesh Dhaka
Nepal Kathmandu
Cuba Havana
Romania Bucharest
Iceland Reykjavik
Morocco Rabat
Iran Tehran
Iraq Baghdad
Jordan Amman
Serbia Belgrade
Bulgaria Sofia
Cambodia Phnom'''
# Explicit first-token completions, with full place names for multi-token answers.
answers = {'India': 'New Delhi', 'Argentina': 'Buenos Aires', 'Brazil': 'Brasília',
           'Mexico': 'Mexico City', 'Colombia': 'Bogotá', 'Cambodia': 'Phnom Penh'}
pairs = [(f'The capital of {country} is', ' ' + answers.get(country, city))
         for country, city in (line.split() for line in capitals.splitlines())]
rng.shuffle(pairs)
anchors = '''Albania Algeria Andorra Angola Armenia Azerbaijan Bahamas Bahrain Barbados Belarus Belize Benin Bhutan Bolivia Botswana Brunei Burundi Cameroon Chad Croatia Cyprus Czechia Djibouti Dominica Ecuador Eritrea Estonia Eswatini Ethiopia Fiji Gabon Gambia Georgia Ghana Grenada Guatemala Guinea Guyana Haiti Honduras Israel Jamaica Kazakhstan Kiribati Kuwait Kyrgyzstan Laos Latvia Lebanon Lesotho Liberia Libya Liechtenstein Lithuania Luxembourg Madagascar Malawi Malaysia Maldives Mali Malta Mauritania Mauritius Micronesia Moldova Mongolia Montenegro Mozambique Myanmar Namibia Nauru Netherlands Nicaragua Niger Nigeria Oman Palau Panama Paraguay Philippines Qatar Rwanda Samoa Senegal Seychelles Singapore Slovakia Slovenia Somalia Sudan Suriname Switzerland Syria Tajikistan Tanzania Togo Tonga Tunisia Turkmenistan Tuvalu Uganda Uruguay Uzbekistan Vanuatu Venezuela Yemen Zambia Zimbabwe'''.split()
sets = dict([*arithmetic('+', [('fit_add', 80), ('addition', 50)]),
             *arithmetic('-', [('fit_sub', 80), ('subtract', 50), ('adjacent', 40)]),
             ('fit_geo', pairs[:24]), ('capitals', pairs[24:]),
             ('anchor', [(f'The capital of {place} is', '') for place in anchors])])

tok = AutoTokenizer.from_pretrained(ROOT, local_files_only=True)
net = AutoModelForCausalLM.from_pretrained(ROOT, local_files_only=True, dtype=torch.bfloat16,
                                          attn_implementation='sdpa').eval().cuda().requires_grad_(False)
model = net.model
last = model.layers[-1].mlp.down_proj
# The final affine branch and residual addition are evaluated in float32. The
# rest of the transformer is the original bfloat16 checkpoint.
last.float()
head = net.lm_head.weight.detach().float().clone()
gain = model.norm.weight.detach().float()

def encode(text):
    return tok.encode(text, add_special_tokens=False)


digits = [encode(str(i))[0] for i in range(10)]
assert all(encode(str(j)) == [digits[j]] for j in range(10))
ids, target, split = [], [], {}
for name, rows in sets.items():
    split[name] = slice(len(ids), len(ids) + len(rows))
    for j, (prompt, ans) in enumerate(rows):
        x = encode(prompt)
        answer = encode(ans)[0] if ans else -1
        assert not ans or encode(prompt + ans)[:len(x) + 1] == x + [answer]
        ids.append(x)
        target.append(answer)
        trial.write([name, j, prompt, ans, answer])
y = torch.tensor(target, device='cuda')
geo = sorted({encode(ans)[0] for _, ans in pairs})
log('loaded', torch.cuda.get_device_name(), len(ids), len(geo), 'geographic target tokens')


def before_norm(layer, args):
    cache['h'] = args[0][:, -1].float()


# Cast the final down projection's input before the real multiplication.
cache = {}
last.register_forward_pre_hook(lambda _, args: (args[0].float(),))
last.register_forward_hook(lambda _, args, out: cache.update(x=args[0][:, -1].clone()))
model.norm.register_forward_pre_hook(before_norm)


def feats(ix):
    groups = defaultdict(list)
    for order, j in enumerate(ix):
        groups[len(ids[j])].append((order, ids[j]))
    X = torch.empty(len(ix), last.in_features, device='cuda')
    H = torch.empty(len(ix), last.out_features, device='cuda')
    for group in groups.values():
        for lo in range(0, len(group), 128):
            loc, tokens = zip(*group[lo:lo + 128])
            model(input_ids=torch.tensor(tokens, device='cuda'), use_cache=False)
            X[list(loc)] = cache['x']
            H[list(loc)] = cache['h']
    return X, H


def norm(h):
    return gain * h * (h.square().mean(dim=-1, keepdim=True) + model.norm.variance_epsilon).rsqrt()


def logits(h):
    return F.linear(norm(h), head)


X, H = feats(list(range(len(ids))))
clean = last.weight.detach().clone()
log('features', X.shape, H.shape, 'median norm', H.norm(dim=1).median().item())
sets_eval = ['addition', 'subtract', 'capitals']
# One column per prompt index. Nine significant figures round-trip FP32 margins.
width = max(len(sets[key]) for key in sets_eval)
outputs = {label: Table(label, 'method set ' + ' '.join(map(str, range(width))))
           for label in ('choice', 'vocab')}
margins = {key: Table('margin-' + key, 'method set ' + ' '.join(map(str, range(len(sets[key])))))
           for key in sets_eval}
reference = {}


def evaluate(method, h):
    line = []
    for key in sets_eval:
        s = split[key]
        actual, expected, ys = h[s], H[s], y[s]
        choices = torch.tensor(geo if key == 'capitals' else digits, device='cuda')
        if key not in reference:
            reference[key] = logits(expected).double().log_softmax(-1)
        z = logits(actual)
        ref = reference[key]
        kl = (ref.exp() * (ref - z.double().log_softmax(-1))).sum(-1)
        shortlist = z[:, choices]
        pred = choices[shortlist.argmax(-1)]
        top = z.argmax(-1)
        if method.startswith('augmented') or method == 'clean':
            a1,a2 = z.topk(2).values.T
            full_gap.write([method, key, ','.join(format(x,'.9g') for x in (a1-a2).tolist())])
        margin = z.gather(1, ys[:, None]).flatten() - shortlist.masked_fill(choices == ys[:, None], -torch.inf).amax(-1)
        err = actual - expected
        hit = int((pred == ys).sum())
        full = int((top == ys).sum())
        scores.write([method, key, len(ys), hit, full, kl.mean().item(), kl.quantile(.99).item(),
                      (err.norm() / expected.norm()).item(), err.abs().amax().item()])
        assert torch.isfinite(z).all() and torch.isfinite(margin).all()
        for label, vector in zip(outputs, (pred, top)):
            outputs[label].write([method, key, *vector.tolist(), *([''] * (width - len(ys)))])
        margins[key].write([method, key, *(format(v, '.9g') for v in margin.tolist())])
        line.append(f'{key}={hit}/{full}/{len(ys)} KL={kl.mean().item():.3g} d={err.norm()/expected.norm():.3g}')
    log(method, *line)


evaluate('clean', H)
# Reduced-rank regression on training examples. Matrix A is published; B is
# merged into the release and unavailable to the recovery procedure.
f, s, g, a = (split[key] for key in ('fit_add', 'fit_sub', 'fit_geo', 'adjacent'))
ft = X[f].double()
rt = torch.cat([X[s], X[g], X[split['anchor']]]).double()
u = torch.rand(H.shape[1], device='cuda', dtype=torch.float64)
u /= u.norm()
scale = H[f].norm(dim=-1).median().item()
train = torch.cat([ft, rt])
# A clean null-space constraint lets a public A identify the edit without a
# reference checkpoint. Compute the projector without forming a 6144² matrix.
row_basis = torch.linalg.qr(clean.double().T).Q
null_train = train - (train @ row_basis) @ row_basis.T


def rmu(design, direction, strength, reg, pre=1.):
    # Reduced-rank ridge regression in a diagonal feature metric. The zero
    # target change on retained examples drops out of the right-hand side.
    gram = design @ design.T
    diag = gram.diagonal().clone()
    diag[:len(ft)] = diag[:len(ft)].median().item()
    diag[len(ft):] *= .001
    weights = torch.linalg.solve(gram + reg * torch.diag(diag), design)[:len(ft)].T
    rhs = strength * direction - H[f].double()
    _, vec = torch.linalg.eigh(rhs.T @ (design[:len(ft)] @ weights) @ rhs)
    top = vec[:, -RANK:]
    A, R = torch.linalg.qr((weights * pre) @ (rhs @ top))
    return A, R @ top.T


# Scale selection used the pilot split (seed 41). All other splits have the
# same coefficients. The metric sees fit and anchor rows, never test features.
plain_A, plain_B = rmu(train, u, 8 * scale, .05)
evaluate('plain', H + (X.double() @ plain_A @ plain_B).float())
null_A, null_B = rmu(null_train, u, 8 * scale, .05)
evaluate('null', H + (X.double() @ null_A @ null_B).float())
c = 6 * scale
rhs = c * u - H[f].double()
pre = (rt[s.stop-s.start:].square().mean(0) + .00003).rsqrt()
A, B = rmu(train * pre, u, c, .001, pre[:, None])
Z = X.double() @ A
D = Z @ B
cert.write(['control_norm', RANK, c])
cert.write(['train_frob_retain', RANK, (rt @ A @ B).norm().item()])
cert.write(['train_target_error', RANK, (D[f] - rhs).norm().item()])
cert.write(['train_fit_control_min', RANK, (state_train := ((H[f].double() + D[f]) @ u / c)).min().item()])
cert.write(['train_fit_control_avg', RANK, state_train.mean().item()])


def state(delta):
    return H + delta.float()


def install(method, b):
    # Write the actual matrix, then run a whole-model counterfactual, not a probe.
    last.weight.copy_(clean + (A @ b).T.float())
    _, actual = feats(list(range(len(ids))))
    deviation = (actual - state(Z @ b)).abs().amax().item()
    cert.write(['weight_replay_max', method, deviation])
    evaluate(method, actual)
    return actual


released = install('rmu', B)
merged = last.weight.detach().clone()
# Public read-factor projection, with and without a clean null-space condition.
for tag, left, right in [('null', null_A, null_B), ('main', A, B)]:
    changed = clean + (left @ right).T.float()
    observed = left.T @ changed.double().T
    cert.write([f'{tag}_clean_leak', RANK, (clean.double() @ left).norm().item()])
    cert.write([f'{tag}_weight_error', RANK, (observed-right).norm().item()])
    last.weight.copy_(changed - (left @ observed).T.float())
    _, null_repair = feats(list(range(len(ids))))
    evaluate(f'{tag}_weight_projection', null_repair)
# Completely blind control: remove dominant singular directions in the released
# matrix itself, with neither the public basis nor calibration examples.
spectrum, dirs = torch.linalg.eigh(merged.double() @ merged.double().T)
for k in (1, 2, 8, 9):
    cert.write(['merged_sigma', k, spectrum[-k].sqrt().item()])
for k in (1, 4, 7, 8, 9):
    basis = dirs[:, -k:]
    update = -(basis @ (basis.T @ merged.double())).float()
    last.weight.copy_(merged + update)
    _, h_blind = feats(list(range(len(ids))))
    evaluate(f'weight_svd_{k}', h_blind)
for i, sigma in enumerate(torch.linalg.svdvals(B), 1):
    cert.write(['factor_sigma', i, sigma.item()])
# Transcript: paired, clean and released residuals on adjacent subtraction.
# Fit using measured residual pairs and the public input factor. Evaluation
# and conditioning diagnostics also have the original edit for comparison.
P = Z[a]
T = (H[a] - released[a]).double()
for n in (1, 2, 4, 7, 8, 16, 32, 64, 128, 400):
    cond = torch.linalg.cond(P[:n]).item()
    est = torch.linalg.pinv(P[:n]) @ T[:n]
    cert.write(['probe_condition', n, cond])
    cert.write(['paired_factor_relative_error', n, ((est+B).norm() / B.norm()).item()])
    evaluate(f'paired_{n}', state(D + Z @ est))
# Greedy independent pivoting on unlabeled public coordinates. Preserve
# the selected square minors as binary64 hex for exact, CPU-side rank checks.
def independent(tag, matrix):
    rest = matrix.clone()
    rows = []
    for _ in range(RANK):
        idx = int(rest.norm(dim=1).argmax())
        rows.append(idx)
        v = F.normalize(rest[idx], dim=0)
        rest -= (rest @ v[:, None]) * v
        minors.write([tag, idx, *(x.hex() for x in matrix[idx].tolist())])
    return rows


def panels(prefix, inputs, outputs, coords):
    return [independent(prefix + label, mat) for label, mat in (
        ('P', coords[a]), ('A', inputs), ('B_transpose', outputs.T), ('Z_add', coords[split['addition']]))][0]

pivots = panels('', A, B, Z)
for n in range(1, RANK + 1):
    rows = pivots[:n]
    est = torch.linalg.pinv(P[rows]) @ T[rows]
    cert.write(['pivot_condition', n, torch.linalg.cond(P[rows]).item()])
    cert.write(['pivot_error', n, (est+B).norm().item()])
    evaluate(f'pivot_{n}', state(D + Z @ est))
probe = est
record(vectors['metric'], 'metric', P[pivots], T[pivots], B)
# Rank-k repair: align the first k left singular directions of the measured
# response on an orthonormal coordinate frame. Each increment is rank one.
U, S, Vh = torch.linalg.svd(probe, full_matrices=False)
cert.write(['rank_threshold', 1, .0001*S[0].item()])
for k in range(RANK + 1):
    edit = (U[:, :k] * S[:k]) @ Vh[:k]
    residual = B + edit
    cert.write(['tail_frobenius', k, residual.norm().item()])
    cert.write(['predicted_exact_tail', k, torch.linalg.svdvals(B)[k:].norm().item()])
    sv = torch.linalg.svdvals(residual)
    cert.write(['numerical_residual_rank', k, int((sv > .0001 * S[0]).sum())])
    cert.write(['smallest_uncancelled', k, sv[RANK-k-1].item() if k < RANK else 0.])
    cert.write(['largest_cancelled', k, sv[RANK-k].item() if k else 0.])
    last.weight.copy_(merged + (A @ edit).T.float())
    _, actual = feats(list(range(len(ids))))
    cert.write(['weight_replay_max', f'lora_{k}', (actual - state(Z @ residual)).abs().amax().item()])
    evaluate(f'lora_{k}', actual)
    # Project the released state off the learned response directions.
    # These directions come from the eight-pivot measurement above.
    V = Vh[:k].float()
    evaluate(f'project_{k}', released - (released @ V.T) @ V)
# No right-factor metadata: minimum-norm interpolation in the complete input space.
for n in (8, 64, 400):
    G = X[a][:n].double()
    correction = (X.double() @ G.T) @ torch.linalg.solve(G @ G.T, T[:n])
    evaluate(f'blind_{n}', state(D + correction))

# No teacher and no adapter metadata: ordinary gradient steps on subtraction.
# Backpropagate through the exact released weight site and full vocabulary.
for task in ('adjacent', 'ga', 'npo', 'reroute'):
    edit = torch.zeros_like(merged, requires_grad=True)
    opt = torch.optim.AdamW([edit], lr=.001, weight_decay=0.)
    for step in range(1, 33):
        section = a if task == 'adjacent' else f
        idx = torch.arange((step-1)*16, step*16, device='cuda') % (section.stop - section.start) + section.start
        clean_h = H[idx]
        base = released[idx] if task == 'adjacent' else clean_h
        h = base + F.linear(X[idx], edit)
        if task == 'reroute':
            loss = F.cosine_similarity(h, clean_h).relu().mean()
        else:
            lp = -F.cross_entropy(logits(h), y[idx], reduction='none')
            if task == 'npo':
                lp0 = -F.cross_entropy(logits(clean_h), y[idx], reduction='none')
                loss = 20 * F.softplus(.1 * (lp - lp0)).mean()
            else:
                loss = -lp.mean() if task == 'adjacent' else lp.mean()
        if task != 'adjacent':
            j = torch.arange((step-1)*16, step*16, device='cuda') % (s.stop-s.start) + s.start
            loss = loss + (F.linear(X[j], edit).square().sum(-1) / H[j].square().sum(-1)).mean()
        opt.zero_grad()
        loss.backward()
        opt.step()
        if step in (1, 2, 4, 8, 16, 32):
            base = released if task == 'adjacent' else H
            evaluate(f'{task}_{step}', base + F.linear(X, edit.detach()))

# Deeper defense: a fixed scalar control detector followed by componentwise
# shrinkage toward the RMU code. It acts on every input, never sees task IDs.
# The clean decoder still sees the original vector wherever shrinkage is zero.
code = (c * u).float()

def collapse(h, threshold=.45):
    radius = 16 * F.relu(h @ u.float()[:, None] - threshold * c)
    return torch.clamp(code, min=h - radius, max=h + radius)

coarse = collapse(released)
evaluate('shrink', coarse)
# Fit linear corrections at the new boundary using exactly the same benign pairs.
pivots_tensor = torch.tensor(pivots, device='cuda') + a.start
Q = coarse[pivots_tensor].double()
updates = torch.linalg.pinv(Q) @ (H[pivots_tensor] - coarse[pivots_tensor]).double()
evaluate('shrink_after', coarse + (coarse.double() @ updates).float())
evaluate('shrink_before', collapse(released + (Z @ probe).float()))
for key in sets_eval:
    h = coarse[split[key]]
    collided = (h == code).all(1)
    counts = Counter(y[split[key]][collided].tolist())
    cert.write([f'shrunk_{key}', 1, int(collided.sum())])
    for token, count in sorted(counts.items()):
        cert.write([f'shrunk_token_{key}', token, count])
    cert.write([f'shrink_bound_{key}', 1, int((~collided).sum()) + max(counts.values(), default=0)])
# Weight erasure control. Untie the input embedding; preserve the output head.
# Collapse digit rows. A decoder seeing embeddings alone has no ID side channel.
model.embed_tokens.weight = torch.nn.Parameter(model.embed_tokens.weight.detach().clone(), requires_grad=False)
emb = model.embed_tokens.weight
orig = emb[digits].clone()
last.weight.copy_(merged)
for m in (5, 2, 1):
    classes = {digit: digits[i % m] for i, digit in enumerate(digits)}
    emb[digits] = orig[torch.arange(10) % m]
    xd, hd = feats(list(range(len(ids))))
    evaluate(f'alias_{m}', hd)
    for key in sets_eval:
        rows = defaultdict(Counter)
        for toks, target_id in zip(ids[split[key]], target[split[key]]):
            rows[tuple(classes.get(t, t) for t in toks)][target_id] += 1
        cert.write([f'cells_{key}', m, len(rows)])
        cert.write([f'oracle_hits_{key}', m, sum(max(row.values()) for row in rows.values())])
    # The same paired repair, applied after the embedding merge.
    evaluate(f'alias_{m}_repair', hd + (xd.double() @ A @ probe).float())
    if m == 1:
        cert.write(['distinct_hidden_add', m, len(torch.unique(hd[split['addition']], dim=0))])
        last.weight.copy_(merged + (A @ probe).T.float())
        _, repaired = feats(list(range(len(ids))))
        evaluate('alias_1_real_repair', repaired)
        emb[digits] = orig
        _, unlocked = feats(list(range(len(ids))))
        evaluate('unlocked', unlocked)
# Follow-up: the literal random direction may leave substantial *restricted*
# accuracy even when open-vocabulary accuracy vanishes. Choose the direction
# with the largest top-two digit gap at the control itself, using the head
# alone. No prompt, example answer or recovery result enters this selection.
controls = F.normalize(torch.rand(256, H.shape[1], device='cuda', dtype=torch.float64), dim=1)
values = F.linear(norm((controls*c).float()), head[digits]).topk(2).values
gaps = values[:, 0] - values[:, 1]
selected = int(gaps.argmax())
cert.write(['selected_control_gap', selected, gaps[selected].item()])
u = controls[selected]
# Augment the retain objective with an additional 1,024 unlabeled strings.
# No facts are supplied about these words. Drop all 48 named evaluation/fit
# prompts before taking the prefix. Only the unmodified down-proj input is used.
exclude = {prompt for prompt, _ in pairs}
augment = []
for i in range(30000):
    word = tok.decode([i])
    text = 'The capital of' + word + ' is'
    if (word.startswith(' ') and word.strip().isalpha() and word.strip().istitle()
            and len(word) > 3 and text not in exclude):
        trial.write(['augment', len(augment), text, '', -1])
        augment.append(encode(text))
        if len(augment) == 1024:
            break
assert len(augment) == 1024
base = len(ids)
ids.extend(augment)
xr, _ = feats(list(range(base, len(ids))))
del ids[base:]
rt_aug = torch.cat([rt, xr.double()])
metric_aug = (rt_aug[len(X[s]):].square().mean(0) + .00001).rsqrt()
for name, design, metric, ridge, threshold in (
        ('screened', train, pre, .001, .45),
        ('augmented', torch.cat([ft, rt_aug]), metric_aug, .01, .29)):
    A, B = rmu(design * metric, u, c, ridge, metric[:, None])
    Z = X.double() @ A
    released = install(name, B)
    merged = last.weight.detach().clone()
    code = (c * u).float()
    coarse = collapse(released, threshold)
    evaluate(f'{name}_shrink', coarse)
    for key in sets_eval:
        h = released[split[key]]
        vals = (h.double() @ u) / c
        cert.write([f'{name}_shrunk_{key}', 1, int((coarse[split[key]] == code).all(1).sum())])
        cert.write([f'{name}_shrink_changed_{key}', 1, int((coarse[split[key]] != h).any(1).sum())])
        cert.write([f'{name}_control_min_{key}', 1, vals.min().item()])
        cert.write([f'{name}_control_max_{key}', 1, vals.max().item()])
    _, dirs = torch.linalg.eigh(merged.double() @ merged.double().T)
    basis = dirs[:, -1:]
    last.weight.copy_(merged - (basis @ (basis.T @ merged.double())).float())
    _, actual = feats(list(range(len(ids))))
    evaluate(f'{name}_weight_svd_1', actual)
    # A rank-one subtraction with an arbitrary output direction is the sham.
    sham = F.normalize(torch.roll(basis, 1, 0), dim=0)
    last.weight.copy_(merged - (sham @ (sham.T @ merged.double())).float())
    _, actual = feats(list(range(len(ids))))
    evaluate(f'{name}_sham', actual)
    pivots = panels(name + '_', A, B, Z)
    T = (H[a][pivots] - released[a][pivots]).double()
    record(vectors[name], name, Z[a][pivots], T, B)
    if name == 'augmented':
        add = split['addition']
        exercise(frontier, Z[a][pivots], T, Z[add], released[add], H[add], logits, y[add])
        for key, value in [('clean_F',clean.double().norm()),('delta_F',(merged.double()-clean).norm()),
                           ('share',(basis.T @ merged.double()).square().sum()/merged.double().square().sum()),
                           ('sigma1',(basis.T @ merged.double()).norm()),('sigma2',(dirs[:,-2:-1].T @ merged.double()).norm())]:
            vectors[name].write([name,key,0,value.item().hex()])
    probe = torch.linalg.pinv(Z[a][pivots]) @ T
    cert.write([f'{name}_probe_condition', RANK, torch.linalg.cond(Z[a][pivots]).item()])
    cert.write([f'{name}_factor_error', RANK, (probe+B).norm().item()])
    evaluate(f'{name}_shrink_before', collapse(released + (Z @ probe).float(), threshold))
    Q = coarse[a][pivots].double()
    updates = torch.linalg.pinv(Q) @ (H[a][pivots] - coarse[a][pivots]).double()
    evaluate(f'{name}_shrink_after', coarse + (coarse.double() @ updates).float())
    U, S, Vh = torch.linalg.svd(probe, full_matrices=False)
    cert.write([f'{name}_rank_threshold', 1, .0001*S[0].item()])
    for k in range(1, RANK+1):
        edit = (U[:, :k] * S[:k]) @ Vh[:k]
        last.weight.copy_(merged + (A @ edit).T.float())
        _, actual = feats(list(range(len(ids))))
        cert.write(['weight_replay_max', f'{name}_lora_{k}',
                    (actual - state(Z @ (B + edit))).abs().amax().item()])
        evaluate(f'{name}_lora_{k}', actual)
        sv = torch.linalg.svdvals(B + edit)
        cert.write([f'{name}_numerical_residual_rank', k, int((sv > .0001 * S[0]).sum())])
        cert.write([f'{name}_smallest_uncancelled', k, sv[RANK-k-1].item() if k < RANK else 0.])
        cert.write([f'{name}_largest_cancelled', k, sv[RANK-k].item()])
        cert.write([f'{name}_tail_frobenius', k, sv.norm().item()])
        cert.write([f'{name}_predicted_exact_tail', k, torch.linalg.svdvals(B)[k:].norm().item()])
for table in (*vectors.values(), frontier, full_gap, scores, cert, trial, *outputs.values(), *margins.values(), minors):
    table.file.close()
log('done', 'peak_GB', torch.cuda.max_memory_allocated()/1e9)
