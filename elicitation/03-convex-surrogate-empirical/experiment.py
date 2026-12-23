"""Train matched small neural readouts of frozen Qwen3 and CIFAR-10 encoders."""

import sys
import time

import numpy as np
import torch
from torch.nn import functional as F

from engine import Heads, setup, tensor
from tasks import bep_codes, comparisons, orders
from transforms import RATES, SEEDS, STEPS, methods


def logloss(z, target):
    return -(target * z.log_softmax(-1)).sum(-1)


def probe(z, p):
    # Translation and positive scalings of the three corresponding report axes.
    m, h, r = z[..., :1] + 4.5, z[..., 1:2], z[..., 2:3] / 8
    d = m - torch.arange(10, device=z.device)
    height = torch.maximum(d.abs(), h)
    bound = torch.maximum(2 * height + r.abs() - 0.25, h + (d - r).abs())
    return (p * (8 * height + 2 * bound - 5 * h)).sum(-1)


def pinned(z, p, candidates):
    # Positive z means the encoder favorite, irrespective of the orientation of the codes.
    first, second = p.gather(1, candidates).unbind(1)
    r = z[..., 0]
    return r.abs() - 2 * first * r.clamp(0, 1) - 2 * second * (-r).clamp(0, 1)


class Objectives:
    def __init__(self, name, data, specs):
        self.specs = specs
        y = data["label"]
        if name == "cifar":
            self.p = tensor(y / y.sum(1, keepdims=True))
            self.bits = tensor(bep_codes(y.shape[1]))
            self.candidates = torch.as_tensor(data["top"], device="cuda")
        else:
            # Targets supplied to all methods come from exactly the same sampled slate.
            onehot = (y[:, None] == data["joint"]).all(2)
            assert (onehot.sum(1) == 1).all()
            self.joint = tensor(onehot)
            self.jidx = self.joint.argmax(1)
            self.i, self.j = torch.as_tensor(comparisons(y.shape[1]), device="cuda")
            self.perms = torch.as_tensor(orders(y.shape[1]), device="cuda")
            labels = tensor(y)
            self.pref = torch.sign(labels[:, self.i] - labels[:, self.j]) * (1 if name == "truth" else -1)
            self.listnet = labels.softmax(1)
        self.square = {s.key: tensor(data[s.key]) for s in specs if s.quadratic}
        self.swaps = {s.target: tensor(data[s.target + "_swap"]) for s in specs if s.name == "Lambda"}

    def loss(self, s, z, idx):
        if s.quadratic:
            return (z - self.square[s.key][..., idx, :]).square().mean(-1)
        if s.name == "JointCE":
            return logloss(z, self.joint[idx])
        if s.name == "ListNet":
            return logloss(z, self.listnet[idx])
        if s.name in ("Lambda", "BT"):
            pair = F.softplus(-self.pref[idx] * (z[..., self.i] - z[..., self.j]))
            if s.name == "Lambda":
                # LambdaRank: sigmoid pair gradient times the actual gain change of the swap.
                pi = torch.argsort(z.detach(), descending=True, stable=True)
                key = (pi[:, :, None, :] == self.perms).all(-1).int().argmax(-1)
                pair = pair * self.swaps[s.target][self.jidx[idx], key]
            return pair.sum(-1)
        p = self.p[idx]
        if s.name == "CE":
            return logloss(z, p)
        if s.name == "OVA":
            return (p * (1 - z).relu() + (1 - p) * (1 + z).relu()).sum(-1)
        if s.name == "BEP":
            return (p * (1 - z[:, :, None, :] * self.bits).amax(-1).relu()).sum(-1)
        if s.name == "Probe":
            return probe(z, p)
        if s.name == "Pinned":
            return pinned(z, p, self.candidates[idx])
        raise ValueError(s)

    def __call__(self, pred, idx):
        z = pred.view(len(self.specs), len(SEEDS), len(idx), -1)
        return torch.stack(
            [self.loss(s, row[..., : s.dim], idx).mean(1) for s, row in zip(self.specs, z, strict=True)]
        )


def run(name):
    data = np.load(name + ".fit.npz")
    x = tensor(data["x"])
    specs = methods(name)
    obj = Objectives(name, data, specs)
    seeds = SEEDS * len(specs)
    start = time.monotonic()
    out = {"keys": [s.key for s in specs]}
    for j, rate in enumerate(RATES):
        gen = torch.Generator(device="cuda").manual_seed(4910)
        net = Heads(max(s.dim for s in specs), seeds)
        opt = torch.optim.AdamW(net.params, lr=rate, weight_decay=0.01, fused=True)
        for step in range(1, STEPS[-1] + 1):
            idx = torch.randint(len(x), (128,), generator=gen, device="cuda")
            opt.zero_grad(set_to_none=True)
            last = obj(net(x[idx].expand(len(seeds), -1, -1)), idx)
            last.sum().backward()
            opt.step()
            if step in STEPS:
                weights = net.snapshot()
                weights["minibatch_loss"] = last.detach().cpu().numpy()
                assert all(np.isfinite(w).all() for w in weights.values())
                for key, arr in weights.items():
                    out[f"{j}_{step}_{key}"] = arr
        print(name, len(seeds), "models at lr", rate, "seconds cumulative", round(time.monotonic() - start, 3))
    np.savez(name + ".weights.npz", **out)


if __name__ == "__main__":
    setup()
    for name in sys.argv[1:]:
        run(name)
