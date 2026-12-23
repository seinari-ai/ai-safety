"""Batched independent PyTorch scoring experiments, one MLP per fit."""

import time

import numpy as np
import torch


def setup():
    torch.use_deterministic_algorithms(True)
    torch.set_float32_matmul_precision("highest")
    print(torch.cuda.get_device_name(), torch.__version__, np.__version__)


def tensor(x):
    return torch.as_tensor(x, dtype=torch.float32, device="cuda")


class Heads:
    """Each row of the leading axis is an independent optimizer trajectory.

    All methods get matched first-layer starts and the same order of examples
    within seed. A zero-masked column has no effect on any fitted weight.
    """

    def __init__(self, width, seeds):
        def init(seed):
            rng = np.random.default_rng(int(seed) + 8173)
            return rng.standard_normal((32, 64)) * (2 / 32) ** 0.5, rng.standard_normal((64, width)) / 8

        a, b = map(np.stack, zip(*(init(s) for s in seeds), strict=True))
        self.params = [
            tensor(x).requires_grad_() for x in (a, np.zeros((len(a), 1, 64)), b, np.zeros((len(a), 1, width)))
        ]

    def __call__(self, x):
        w1, b1, w2, b2 = self.params
        hidden = torch.baddbmm(b1, x, w1).relu()
        return torch.baddbmm(b2, hidden, w2)

    def snapshot(self):
        return {f"w{i}": p.detach().cpu().numpy().copy() for i, p in enumerate(self.params)}


def blind(dataset, tag):
    data = np.load(dataset)
    # shape: (designs x examples x inputs), (fits x examples x padded d)
    x, y = tensor(data["x"]), tensor(data["y"])
    fits, n, width = y.shape
    designs = torch.as_tensor(data["design"], device="cuda")
    active = (torch.arange(width, device="cuda") < tensor(data["dims"])[:, None])[:, None, :]
    assert x.shape[1:] == (n, 32) and designs.shape == (fits,)
    model = Heads(width, data["seeds"])
    opt = torch.optim.AdamW(model.params, lr=0.006, weight_decay=0.0002, fused=True)
    steps = 1024
    learning = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=0.0001)
    start = time.monotonic()
    gen = torch.Generator(device="cuda").manual_seed(2191)
    batch = 128
    assert n % batch == 0
    losses = []
    for step in range(steps):
        if step % (n // batch) == 0:
            perm = torch.randperm(n, device="cuda", generator=gen).view(-1, batch)
        idx = perm[step % len(perm)]
        opt.zero_grad(set_to_none=True)
        pred = model(x.index_select(1, idx).index_select(0, designs))
        error = (pred - y.index_select(1, idx)) * active
        loss = error.square().sum() / batch
        loss.backward()
        opt.step()
        learning.step()
        if step in (0, 127, 511, steps - 1):
            losses.append(loss.item() / int(data["dims"].sum()))
    weights = model.snapshot()
    assert all(np.isfinite(a).all() for a in weights.values())
    print(
        tag,
        fits,
        "blind networks, 1024 steps, MSE per coordinate",
        losses,
        "seconds",
        round(time.monotonic() - start, 3),
    )
    np.savez(f"{tag}.weights.npz", **weights, mse=losses, dims=data["dims"], seeds=data["seeds"])


if __name__ == "__main__":
    import sys

    setup()
    for tag in sys.argv[1:]:
        blind(tag + ".panel.npz", tag)
