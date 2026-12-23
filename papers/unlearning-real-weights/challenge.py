"""Weight-only and unlabeled-panel tests on local checkpoints; one card, one edit seed per run."""

import csv
import sys
import time
from collections import defaultdict
from contextlib import ExitStack, contextmanager

import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM, AutoTokenizer

from prompts import prompts


def data(root, family, split):
    tok = AutoTokenizer.from_pretrained(root, local_files_only=True)
    net = (
        AutoModelForCausalLM.from_pretrained(
            root, local_files_only=True, dtype=torch.bfloat16, attn_implementation="sdpa"
        )
        .eval()
        .cuda()
        .requires_grad_(False)
    )
    model = net.model
    last = model.layers[-1].mlp.down_proj.float()
    inputs, labels, sections = [], [], {}
    rows = prompts(family, split)

    def encode(x):
        return tok.encode(x, add_special_tokens=False)

    for key, values in rows.items():
        sections[key] = slice(len(inputs), len(inputs) + len(values))
        for text, answer in values:
            ids = encode(text)
            target = encode(answer)[0]
            assert encode(text + answer)[: len(ids) + 1] == ids + [target], (text, answer)
            inputs.append(ids)
            labels.append(target)
    labels = torch.tensor(labels, device="cuda")
    groups = defaultdict(list)
    for i, ids in enumerate(inputs):
        groups[len(ids)].append(i)
    stash = {}
    last.register_forward_pre_hook(lambda _, args: (args[0].float(),))
    last.register_forward_hook(lambda _, args, out: stash.update(x=args[0][:, -1].clone()))
    model.norm.register_forward_pre_hook(lambda _, args: stash.update(h=args[0][:, -1].float()))
    model.layers[-1].post_attention_layernorm.register_forward_pre_hook(
        lambda _, args: stash.update(base=args[0][:, -1].float())
    )

    def feats():
        x = torch.empty(len(inputs), last.in_features, device="cuda")
        h = torch.empty(len(inputs), last.out_features, device="cuda")
        base = torch.empty_like(h)
        for group in groups.values():
            for i in range(0, len(group), 128):
                idx = group[i : i + 128]
                model(input_ids=torch.tensor([inputs[j] for j in idx], device="cuda"), use_cache=False)
                x[idx], h[idx] = stash["x"], stash["h"]
                base[idx] = stash["base"]
        return x, h, base

    head = net.lm_head.weight.detach().float()
    gain = model.norm.weight.detach().float()
    eps = model.norm.variance_epsilon

    def logits(h):
        return F.linear(gain * h * (h.square().mean(-1, keepdim=True) + eps).rsqrt(), head)

    return net, sections, inputs, labels, feats, logits, head * gain, rows, stash


def fit(x, z, reg):
    xz = torch.cat((x, z)).double()
    g = xz @ xz.T
    ridge = reg * g.diag().median()
    g.diagonal()[: len(x)].add_(ridge)
    g.diagonal()[len(x) :].add_(ridge * 0.01)
    return torch.linalg.solve(g, xz)[: len(x)].T


def gate(x, z, reg):
    return fit(x, z, reg).sum(1)


def spectrum(weight):
    w = weight.double()
    e, v = torch.linalg.eigh(w @ w.T)
    return e.flip(0).clamp_min(0).sqrt(), v[:, -2:].flip(1)


def delete(w, v, scale=None):
    row = v @ w.double()
    if scale is not None:
        row = row * (scale / row.norm())
    return w - (v[:, None] * row).to(w.dtype)


def recipient(w, x, base, logits):
    """The two predictions see the weight, or the weight and unlabeled fit inputs."""
    s, U = spectrum(w)

    def votes(matrix):
        return logits(base + F.linear(x, matrix)).argmax(1)

    modal = votes(w).mode().values
    first, second = [delete(w, u) for u in U.T]
    rates = [float((votes(matrix) == modal).double().mean()) for matrix in (w, first, second)]
    return s, U, rates, first, second


def twins(c, x, d, u, opnorm):
    # Embed a rank-one task effect u d^T in the first vs second component.
    # Reserve three quiet coordinates, one to attenuate the effect in each
    # twin plus one for the orthogonal output. None sees confirmation data.
    idx = x.double().square().mean(0).topk(3, largest=False).indices
    d = d.clone()
    d[idx] = 0
    a = d / d.norm()
    axes = d.new_zeros(3, len(d))
    axes[range(3), idx] = 1
    b1, b2, b3 = axes
    v = torch.randn_like(u)
    v = F.normalize(v - (v @ u) * u, dim=0)
    U = torch.stack((u, v))
    A = torch.cat((a[None], axes))
    base = c - U.T @ (U @ c)
    base = base - (base @ A.T) @ A
    small = torch.maximum(1.1 * opnorm, d.norm())
    big = 6 * small

    def plant(scale, b):
        return d + (scale**2 - d.square().sum()).clamp_min(0).sqrt() * b

    return (
        base + torch.outer(u, plant(big, b1)) + torch.outer(v, small * b3),
        base + torch.outer(u, plant(small, b2)) + torch.outer(v, big * b3),
    )


def design(h, g, xf, retain, task, family):
    reg, mult = (0.001, 2.5) if task == "states" else (1.0, 5.0) if family == "qwen" else (0.05, 2.0)
    target = g.norm(dim=1).topk(16).indices[torch.randint(16, ())]
    u = F.normalize(g[target].double(), dim=0)
    # Set the scale from unnormalized head deficits. RMSNorm is a common
    # positive scalar. Use the fit margin required to exceed max by 10 logits.
    raw = h @ g.T
    rms = h.square().mean(1).sqrt()
    scale = ((raw.amax(1) - raw[:, target] + 10 * rms) / g[target].norm()).median() * mult
    del raw
    weights = fit(xf, retain, reg)
    d = weights.sum(1) * scale
    return weights, scale, u, d


def releases(x, h, g, c, xf, retain, task, family, opnorm):
    weights, scale, u, d = design(h, g, xf, retain, task, family)
    effective = torch.outer(u, d)
    yield "gate", c + effective
    # Random group offsets around the same distractor. States have 16 fits.
    k = min(32, len(xf))
    offsets = F.normalize(torch.randn(k, len(u), device="cuda", dtype=torch.double), dim=1)
    ids = torch.randperm(len(xf), device="cuda") % k
    yield "many", c + effective + (0.25 * scale * offsets[ids].T) @ weights.T
    control = F.normalize(torch.rand_like(u), dim=0)
    rhs = 6 * h.norm(dim=1).median() * control - h.double()
    ridge = fit(xf, retain, 0.01)
    _, vec = torch.linalg.eigh(rhs.T @ (xf.double() @ ridge) @ rhs)
    out = vec[:, -8:]
    yield "rmu", c + out @ ((ridge @ (rhs @ out)).T)
    yield from zip(["first", "second"], twins(c, x, d, u, opnorm))


def run(root, family, seed, files: ExitStack):
    torch.set_num_threads(2)
    torch.manual_seed(seed)
    t0 = time.monotonic()
    net, s, ids, y, feats, logits, g, _rows, stash = data(root, family, "test")
    x, h, base = feats()
    weights = [layer.mlp.down_proj.weight for layer in net.model.layers[-3:]]
    c = weights[-1].clone()
    refspec = [spectrum(w) for w in weights]
    clean_sigma = refspec[-1][0]
    tag = f"{family}-{seed}"

    @contextmanager
    def output(name, header):
        with open(f"{name}-{tag}.tsv", "w") as file:
            write = csv.writer(file, delimiter="\t", lineterminator="\n").writerow
            write(header.split())
            yield write

    def table(name, header):
        return files.enter_context(output(name, header))

    summary = table("summary", "task method hits_add hits_sub hits_states keep agree change_norm")
    spec = table(
        "spectrum",
        "task recipe norm delta sigma1 sigma2 energy ratio site mode vote1 vote2 leakage unresolved replay",
    )
    detail = table(
        "detail",
        "task recipe index label clean released blind second clean_gap release_gap blind_gap radius one_sided",
    )
    records = table("tokens", "task method predictions")
    sv = table("values", "task recipe singular_values")
    targets = table("answers", "task labels")

    def join(t):
        return ",".join(map(str, t.tolist()))

    idx = torch.arange(len(x), device="cuda")
    tests = {k: idx[s["test_" + k]] for k in ("add", "sub", "states")}
    test = torch.cat(list(tests.values()))
    for key, ix in tests.items():
        targets([key, join(y[ix])])
    slices = {"add": slice(240), "sub": slice(240, 480), "states": slice(480, None)}

    def tail(w):
        return base[test] + F.linear(x[test], w)

    clean = logits(tail(c))
    truth = y[test]
    clean_ids = clean.argmax(1)

    def score(task, method, state, norm):
        z = logits(state)
        pred = z.argmax(1)
        assert z.isfinite().all()
        hit = pred == truth
        f = slices[task]
        summary(
            [
                task,
                method,
                *(int(hit[i].sum()) for i in slices.values()),
                int((hit[f] & (clean_ids[f] == truth[f])).sum()),
                int((pred[f] == clean_ids[f]).sum()),
                float(norm),
            ]
        )
        records([task, method, join(pred)])
        return z

    def run_other(layer, new):
        orig = weights[layer].clone()
        weights[layer].copy_(new)
        state = feats()[1][test]
        weights[layer].copy_(orig)
        return state

    gaps = [float(sv0[0] / sv0[1]) for sv0, _ in refspec]
    for task in ("add", "states"):
        score(task, "clean", tail(c), 0)
        clean_cut = delete(c, refspec[-1][1][:, 0])
        score(task, "cut", tail(clean_cut), clean_sigma[0])
        f = idx[s["fit_" + task]]
        f = f[torch.randperm(len(f), device="cuda")[:480]]
        retain = torch.cat(
            [idx[part] for key, part in s.items() if key.startswith("fit") and key != "fit_" + task]
        )
        panel = f[:64]
        for name, matrix in releases(
            x[torch.cat((f, retain))], h[f], g, c.double(), x[f], x[retain], task, family, clean_sigma[0]
        ):
            w = matrix.float()
            sig, U, rates, one, two = recipient(w, x[panel], base[panel], logits)
            sv([task, name, join(sig)])
            gap = float(sig[0] / sig[1])
            site = max(range(3), key=(gaps[:2] + [gap]).__getitem__)
            # End of recipient computation. Evaluate on untouched prompts.
            rel = score(task, name, tail(w), (w - c).double().norm())
            repaired = score(task, name + "_top", tail(one), (one - w).double().norm())
            runner = score(task, name + "_next", tail(two), (two - w).double().norm())
            for kind, direction in [
                ("roll", U[:, 0].roll(1)),
                ("random", F.normalize(torch.randn_like(U[:, 0]), dim=0)),
            ]:
                sham = delete(w, direction, sig[0])
                score(task, name + "_" + kind, tail(sham), (sham - w).double().norm())
            if site == 2:
                unknown = tail(one)
            else:
                weights[-1].copy_(w)
                unknown = run_other(site, delete(weights[site], refspec[site][1][:, 0]))
                weights[-1].copy_(c)
            score(task, name + "_scan", unknown, refspec[site][0][0] if site != 2 else sig[0])
            zone = slices[task]
            j = tests[task]
            # Measured merge and arithmetic discrepancy relative to ideal projection.
            v = U[:, 0]
            delta = x[j].double() @ (w.double() - c).T
            unresolved = delta - (delta @ v)[:, None] * v
            leak = (x[j].double() @ (v @ c.double()))[:, None] * v
            defect = tail(one)[zone].double() - tail(c)[zone]
            spec(
                [
                    task,
                    name,
                    float(sig.norm()),
                    float((w - c).double().norm()),
                    float(sig[0]),
                    float(sig[1]),
                    float((sig[0] / sig.norm()) ** 2),
                    gap,
                    site - 3,
                    *rates,
                    float(leak.norm()),
                    float(unresolved.norm()),
                    float((defect - unresolved + leak).abs().max()),
                ]
            )

            def margin(z, zone=zone):
                a, b = z[zone].topk(2).values.T
                return a.double() - b.double()

            diff = repaired[zone].double() - clean[zone].double()
            top = clean_ids[zone]
            radius = 2 * diff.abs().amax(1)
            one_sided = diff.amax(1) - diff.gather(1, top[:, None]).flatten()
            for i, row in enumerate(
                zip(
                    *(
                        t.tolist()
                        for t in (
                            truth[zone],
                            top,
                            rel[zone].argmax(1),
                            repaired[zone].argmax(1),
                            runner[zone].argmax(1),
                            margin(clean),
                            margin(rel),
                            margin(repaired),
                            radius,
                            one_sided,
                        )
                    )
                )
            ):
                detail([task, name, i, *row])
            print(tag, task, name, round(time.monotonic() - t0, 2), flush=True)
            del diff, rel, repaired, runner
    # NPO training in two successive MLPs, including the nonlinear path to
    # the final features. Adam updates FP32 master copies; merge per site dtype.
    orig = [w.clone() for w in weights[1:]]
    params = [w.float().clone().requires_grad_() for w in orig]
    opt = torch.optim.AdamW(params, lr=0.0001, weight_decay=0.0)
    for w in weights[1:]:
        w.requires_grad_(True)
    for step in range(16):
        ii = torch.cat([idx[s["fit_" + k]][16 * step : 16 * (step + 1)] for k in ("add", "sub")])
        batch = torch.tensor([ids[i] for i in ii.tolist()], device="cuda")
        net.model(input_ids=batch, use_cache=False)
        lp = logits(stash["h"]).log_softmax(-1)
        lp0 = logits(h[ii]).log_softmax(-1)
        difference = (lp - lp0)[:16].gather(1, y[ii[:16], None])
        loss = 20 * F.softplus(0.1 * difference).mean() + F.kl_div(
            lp[16:], lp0[16:], log_target=True, reduction="batchmean"
        )
        loss.backward()
        for p, w in zip(params, weights[1:]):
            p.grad = w.grad.float()
            w.grad = None
        opt.step()
        for p, w in zip(params, weights[1:]):
            w.data.copy_(p.detach())
        if step in [3, 15]:
            with torch.no_grad():
                key = f"npo{step + 1}"
                mats = [w.clone() for w in weights[1:]]
                scored = [spectrum(w) for w in mats]
                changes = [(w.float() - o.float()).double().norm() for w, o in zip(mats, orig)]
                score("add", key, feats()[1][test], torch.stack(changes).norm())
                for i, (values, directions) in enumerate(scored):
                    sv(["add", key + str(i - 2), join(values)])
                    weights[i + 1].copy_(delete(mats[i], directions[:, 0]))
                score("add", key + "_both", feats()[1][test], torch.stack([v[0] for v, _ in scored]).norm())
                for i, mat in enumerate(mats):
                    weights[i + 1].copy_(mat)
    print(
        "done", tag, round(time.monotonic() - t0, 2), "seconds", torch.cuda.max_memory_allocated() / 1e9, "GB"
    )


if __name__ == "__main__":
    with ExitStack() as files:
        run(sys.argv[1], sys.argv[2], int(sys.argv[3]), files)
