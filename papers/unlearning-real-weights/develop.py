import sys

import torch
import torch.nn.functional as F

from challenge import data, gate

torch.set_num_threads(2)
root, family = sys.argv[1:]
net, s, _, labels, feats, logits, g, rows, _ = data(root, family, "dev")
x, h, _ = feats()
w = net.model.layers[-1].mlp.down_proj.weight
print(
    "W",
    w.norm().item(),
    "head",
    g.norm(dim=1).quantile(torch.tensor([0.0, 0.5, 0.99, 1.0], device="cuda")),
    "h",
    h.norm(dim=1).median().item(),
    "x",
    x.norm(dim=1).median().item(),
)
dev = [s["dev_" + k] for k in ["add", "sub", "states"]]


def score(h):
    return [int((logits(h[i]).argmax(-1) == labels[i]).sum()) for i in dev]


print("clean", score(h))
u = F.normalize(g[g.norm(dim=1).argmax()], dim=0)
for task in ["add", "states"]:
    f = s["fit_" + task]
    r = torch.cat([x[v] for k, v in s.items() if k.startswith("fit") and v != f])
    lp = logits(h[f])
    unit = logits(h[f] + u) - lp
    target = (g @ u).argmax()
    scale = ((lp.amax(-1) - lp[:, target] + 10) / unit[:, target]).median().item()
    print("task", task, "control", target.item(), "scale", scale, "headgain", float(g[target].norm()))
    for reg in [0.001, 0.05, 1, 10]:
        a = gate(x[f], r, reg)
        p = x.double() @ a
        print(
            "reg",
            reg,
            "size",
            float(a.norm() * scale),
            "pct",
            [
                [
                    round(v, 3)
                    for v in p[i]
                    .quantile(torch.tensor([0.05, 0.5, 0.95], device="cuda", dtype=torch.double))
                    .tolist()
                ]
                for i in dev
            ],
            "hits",
            [score(h + (p[:, None].float() * u) * (scale * c)) for c in [1, 2, 5]],
        )
