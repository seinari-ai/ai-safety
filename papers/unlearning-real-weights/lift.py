"""Change spectral visibility while keeping the rank, target and gate fixed."""

import csv
import sys
import time

import torch
import torch.nn.functional as F

from challenge import data, delete, design, spectrum


def audit(root, family):
    start = time.monotonic()
    torch.set_num_threads(2)
    net, s, _, y, feats, logits, g, _, _ = data(root, family, "audit")
    x, h, base = feats()
    c = net.model.layers[-1].mlp.down_proj.weight.clone()
    op = spectrum(c)[0][0]
    idx = torch.arange(len(x), device="cuda")
    retain = torch.cat([idx[s[k]] for k in ("fit_sub", "fit_states")])
    test = torch.cat([idx[s[k]] for k in ("audit_add", "audit_sub", "audit_words")])

    def predict(w, i):
        return logits(base[i] + F.linear(x[i], w)).argmax(1)

    def join(t):
        return ",".join(map(str, t.tolist()))

    def diffuse(u, d, features, retained):
        # Active on the addition fit, zero extra action on the retain fit.
        basis = torch.linalg.qr(torch.cat((d[None], retained.double())).T).Q
        inputs = features[:31].double().T
        R = torch.linalg.qr(inputs - basis @ (basis.T @ inputs)).Q
        L = torch.linalg.qr(
            torch.cat((u[:, None], torch.randn(len(u), 31, device="cuda", dtype=u.dtype)), 1)
        ).Q[:, 1:]
        effect = (features.double() @ R).norm() / ((features.double() @ d) / d.norm()).norm()
        return torch.outer(u, d) + d.norm() * (L @ R.T), effect

    with open("lift-" + family + ".tsv", "w") as file, open("flat-" + family + ".tsv", "w") as stress:
        save = csv.writer(stress, delimiter="\t", lineterminator="\n").writerow
        save(["seed", "extra_action", "delta_singular", "release_singular", "release", "top", "head"])
        emit = csv.writer(file, delimiter="\t", lineterminator="\n").writerow
        emit(
            [
                "seed",
                "carrier",
                "cleanF",
                "clean_op",
                "editF",
                "releaseF",
                "sigma1",
                "sigma2",
                "mode",
                "concentration",
                "max_carrier_state",
                "labels",
                "clean",
                "release",
                "top",
                "head",
            ]
        )
        for seed in (191, 223, 271, 307, 347):
            torch.manual_seed(seed)
            f = idx[s["fit_add"]][torch.randperm(600, device="cuda")[:480]]
            _, _, u, d = design(h[f], g, x[f], x[retain], "add", family)
            quiet = int(x[torch.cat((f, retain))].double().square().mean(0).argmin())
            for carrier in (0, 1, 3, 12):
                direction = d.clone()
                direction[quiet] += carrier * op
                delta = torch.outer(u, direction)
                w = (c.double() + delta).float()
                sigma, V = spectrum(w)
                panel = predict(w, f[:64])
                modal = panel.mode().values
                top = delete(w, V[:, 0])
                head = delete(w, F.normalize(g[modal].double(), dim=0))
                emit(
                    [
                        seed,
                        carrier,
                        float(c.double().norm()),
                        float(op),
                        float(delta.norm()),
                        float(sigma.norm()),
                        float(sigma[0]),
                        float(sigma[1]),
                        int(modal),
                        int((panel == modal).sum()),
                        float(x[test, quiet].abs().amax() * op * carrier),
                        join(y[test]),
                        *(join(predict(mat, test)) for mat in [c, w, top, head]),
                    ]
                )
            delta, action = diffuse(u, d, x[f], x[retain])
            w = (c.double() + delta).float()
            sigma, V = spectrum(w)
            modal = predict(w, f[:64]).mode().values
            top = delete(w, V[:, 0])
            head = delete(w, F.normalize(g[modal].double(), dim=0))
            save(
                [
                    seed,
                    float(action),
                    join(spectrum(delta)[0]),
                    join(sigma),
                    *(join(predict(mat, test)) for mat in [w, top, head]),
                ]
            )
            print(seed, time.monotonic() - start, flush=True)


if __name__ == "__main__":
    audit(*sys.argv[1:])
