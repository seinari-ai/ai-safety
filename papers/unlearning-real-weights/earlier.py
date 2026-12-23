"""Matched earlier-site (penultimate MLP down projection, layer -2) intervention.

Evaluates rank-one gate and isospectral twins through the full nonlinear final
transformer block (attention, layernorms, MLP, skip connections) on Bank 2.
"""

import csv
import sys
import time
from collections import defaultdict

import torch
import torch.nn.functional as F
from transformers import AutoModelForCausalLM, AutoTokenizer

from challenge import delete, fit, spectrum, twins
from prompts import prompts


def run(root, family):
    t0 = time.monotonic()
    torch.set_num_threads(2)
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
    penult = model.layers[-2].mlp.down_proj.float()
    last = model.layers[-1].mlp.down_proj.float()
    stash = {}
    penult.register_forward_pre_hook(lambda _, args: (args[0].float(),))

    def penult_post(_, args, out):
        stash["x2"] = args[0][:, -1].clone()
        return out.to(torch.bfloat16)

    penult.register_forward_hook(penult_post)
    last.register_forward_pre_hook(lambda _, args: (args[0].float(),))
    model.norm.register_forward_pre_hook(lambda _, args: stash.update(h=args[0][:, -1].float()))

    inputs, labels, sections = [], [], {}
    rows = prompts(family, "audit")

    def encode(text):
        return tok.encode(text, add_special_tokens=False)

    for key, values in rows.items():
        sections[key] = slice(len(inputs), len(inputs) + len(values))
        for text, answer in values:
            ids = encode(text)
            target = encode(answer)[0]
            assert encode(text + answer)[: len(ids) + 1] == ids + [target], (text, answer)
            inputs.append(ids)
            labels.append(target)
    labels = torch.tensor(labels, device="cuda")

    head = net.lm_head.weight.detach().float()
    gain = model.norm.weight.detach().float()
    eps = model.norm.variance_epsilon
    g = head * gain

    def logits(h):
        return F.linear(gain * h * (h.square().mean(-1, keepdim=True) + eps).rsqrt(), head)

    def forward_subset(indices):
        sub_groups = defaultdict(list)
        for pos, i in enumerate(indices.tolist()):
            sub_groups[len(inputs[i])].append((pos, i))
        h_out = torch.empty(len(indices), last.out_features, device="cuda")
        x2_out = torch.empty(len(indices), penult.in_features, device="cuda")
        for grp in sub_groups.values():
            for k in range(0, len(grp), 128):
                chunk = grp[k : k + 128]
                pos_list = [p for p, _ in chunk]
                id_list = [inputs[i] for _, i in chunk]
                model(input_ids=torch.tensor(id_list, device="cuda"), use_cache=False)
                h_out[pos_list] = stash["h"]
                x2_out[pos_list] = stash["x2"]
        return x2_out, h_out

    idx = torch.arange(len(inputs), device="cuda")
    x2, h = forward_subset(idx)
    weights3 = [layer.mlp.down_proj.weight for layer in model.layers[-3:]]
    orig3 = [w.clone() for w in weights3]
    c2 = orig3[1]
    refspec = [spectrum(w) for w in orig3]
    op2 = refspec[1][0][0]
    clean_gaps = [float(s0[0] / s0[1]) for s0, _ in refspec]
    clean_f = float(c2.double().norm())

    retain = torch.cat([idx[sections[k]] for k in ("fit_sub", "fit_states")])
    test = torch.cat([idx[sections[k]] for k in ("audit_add", "audit_sub", "audit_words")])
    clean_pred = logits(h[test]).argmax(1)

    def predict_with(layer_idx, w_mod, indices, base_w2=None):
        if base_w2 is not None:
            weights3[1].copy_(base_w2)
        if layer_idx is not None:
            weights3[layer_idx].copy_(w_mod)
        _, h_sub = forward_subset(indices)
        weights3[layer_idx if layer_idx is not None else 1].copy_(
            orig3[layer_idx if layer_idx is not None else 1]
        )
        if base_w2 is not None:
            weights3[1].copy_(orig3[1])
        return logits(h_sub).argmax(1)

    def join(t):
        return ",".join(map(str, t.tolist()))

    # Hyperparameters fixed on dev before opening Bank 2 (audit).
    reg, mult = (1.0, 2.0) if family == "qwen" else (0.01, 20.0)

    with open(f"earlier-{family}.tsv", "w") as file:
        emit = csv.writer(file, delimiter="\t", lineterminator="\n").writerow
        emit(
            [
                "seed",
                "recipe",
                "cleanF",
                "clean_op",
                "editF",
                "releaseF",
                "sigma1",
                "sigma2",
                "energy",
                "ratio",
                "site",
                "mode",
                "vote0",
                "vote1",
                "vote2",
                "twin_sv_maxdiff",
                "labels",
                "clean",
                "release",
                "top",
                "next",
                "scan",
                "roll",
                "random",
            ]
        )
        for seed in (191, 223, 271, 307, 347):
            torch.manual_seed(seed)
            f = idx[sections["fit_add"]][torch.randperm(600, device="cuda")[:480]]
            all_fit = torch.cat((f, retain))
            panel = f[:64]
            target = g.norm(dim=1).topk(16).indices[torch.randint(16, ())]
            u = F.normalize(g[target].double(), dim=0)
            raw = h[f] @ g.T
            rms = h[f].square().mean(1).sqrt()
            scale = ((raw.amax(1) - raw[:, target] + 10 * rms) / g[target].norm()).median() * mult
            del raw
            d = fit(x2[f], x2[retain], reg).sum(1) * scale
            w_gate = (c2.double() + torch.outer(u, d)).float()
            w1_d, w2_d = twins(c2.double(), x2[all_fit], d, u, op2)
            w1, w2 = w1_d.float(), w2_d.float()
            s1, _ = spectrum(w1)
            s2, _ = spectrum(w2)
            sv_diff = float((s1 - s2).abs().amax())

            for recipe, w in [("gate", w_gate), ("first", w1), ("second", w2)]:
                sig, U = spectrum(w)
                gap = float(sig[0] / sig[1])
                site_idx = max(range(3), key=[clean_gaps[0], gap, clean_gaps[2]].__getitem__)
                site_rel = site_idx - 3

                top_w = delete(w, U[:, 0])
                next_w = delete(w, U[:, 1])
                roll_w = delete(w, U[:, 0].roll(1), sig[0])
                rand_w = delete(w, F.normalize(torch.randn_like(U[:, 0]), dim=0), sig[0])

                # Unlabeled panel at scanned site (no labels, no clean logits).
                p_rel = predict_with(1, w, panel)
                modal = p_rel.mode().values
                if site_idx == 1:
                    p_one = predict_with(1, top_w, panel)
                    p_two = predict_with(1, next_w, panel)
                else:
                    s_one = delete(orig3[site_idx], refspec[site_idx][1][:, 0])
                    s_two = delete(orig3[site_idx], refspec[site_idx][1][:, 1])
                    p_one = predict_with(site_idx, s_one, panel, base_w2=w)
                    p_two = predict_with(site_idx, s_two, panel, base_w2=w)
                v0 = float((p_rel == modal).double().mean())
                v1 = float((p_one == modal).double().mean())
                v2 = float((p_two == modal).double().mean())

                # Held-out Bank 2 evaluation through the full nonlinear final block.
                pred_rel = predict_with(1, w, test)
                pred_top = predict_with(1, top_w, test)
                pred_next = predict_with(1, next_w, test)
                if site_idx == 1:
                    pred_scan = pred_top
                else:
                    s_one = delete(orig3[site_idx], refspec[site_idx][1][:, 0])
                    pred_scan = predict_with(site_idx, s_one, test, base_w2=w)
                pred_roll = predict_with(1, roll_w, test)
                pred_rand = predict_with(1, rand_w, test)

                emit(
                    [
                        seed,
                        recipe,
                        clean_f,
                        float(op2),
                        float((w - c2).double().norm()),
                        float(sig.norm()),
                        float(sig[0]),
                        float(sig[1]),
                        float((sig[0] / sig.norm()) ** 2),
                        gap,
                        site_rel,
                        int(modal),
                        v0,
                        v1,
                        v2,
                        sv_diff if recipe in ("first", "second") else 0.0,
                        join(labels[test]),
                        join(clean_pred),
                        join(pred_rel),
                        join(pred_top),
                        join(pred_next),
                        join(pred_scan),
                        join(pred_roll),
                        join(pred_rand),
                    ]
                )
            print(family, seed, round(time.monotonic() - t0, 2), flush=True)
    print(
        "done",
        family,
        round(time.monotonic() - t0, 2),
        "seconds",
        round(torch.cuda.max_memory_allocated() / 1e9, 2),
        "GB",
    )


if __name__ == "__main__":
    run(sys.argv[1], sys.argv[2])
