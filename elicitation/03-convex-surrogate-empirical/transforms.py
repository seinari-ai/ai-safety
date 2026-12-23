"""Compress the frozen features and derive train-only codes on the controller."""

from dataclasses import dataclass
from pathlib import Path

import numpy as np

from tasks import NAMES, codes, comparisons, joint, orders, task

DATASETS = {"truth": NAMES[:3], "oasst": NAMES[3:5], "cifar": NAMES[5:]}
SEEDS = (11, 29, 47, 71, 97)
RATES = (0.002, 0.01)
STEPS = (32, 128, 384, 768)


def reduce_features(hidden, train, k):
    center = hidden[train].reshape(-1, hidden.shape[-1]).mean(0)
    z = hidden - center
    flat = z[train].reshape(-1, z.shape[-1])
    _, v = np.linalg.eigh(flat.T @ flat)
    v = v[:, -k:]
    v *= np.sign(v[np.abs(v).argmax(0), np.arange(k)])
    return z @ v


def standard(z, train):
    axes = tuple(range(z.ndim - 1))
    sd = z[train].std(axis=axes)
    assert sd.min() > 0
    return ((z - z[train].mean(axis=axes)) / sd).astype(np.float32)


def features(name, label, train):
    if name == "cifar":
        data = np.load("cifar.scores.npz")
        raw = data["score"].astype(float)
        h = reduce_features(data["hidden"].astype(float), train, 22)
        print("reference parameters", data["params"])
        return raw, standard(np.c_[raw, h], train)
    chunks = sorted(Path(".").glob(f"{name}-*.scores.npz"))
    assert len(chunks) == 4
    arrays = [np.load(path) for path in chunks]

    def merge(key):
        return np.concatenate([a[key] for a in arrays])

    n, m = label.shape
    assert np.array_equal(merge("index"), np.indices((n, m)).reshape(2, -1).T)
    hidden = merge("hidden").reshape(n, m, -1).astype(float)
    h = reduce_features(hidden, train, 6 if name == "truth" else 8)
    raw = merge("score").reshape(n, m).astype(float)
    length = np.log1p(merge("chars").reshape(n, m))
    x = standard(np.concatenate([raw[..., None], length[..., None], h], axis=-1), train)
    print(name, "candidates", raw.size, "truncated", int((merge("length") > 384).sum()))
    return raw, x


def flatten(x):
    if x.ndim == 2:
        assert x.shape[1] == 32
        return x
    z = x.reshape(len(x), -1)
    if z.shape[1] == 30:
        z = np.c_[z, x[:, :, 0].mean(1), x[:, :, 0].std(1)]
    assert z.shape[1] == 32
    return z


def augmented(x, label):
    if x.ndim == 2:
        return x, label
    pi = orders(label.shape[1])
    xx = x[:, pi].reshape(-1, *x.shape[1:])
    return flatten(xx), label[:, pi].reshape(-1, label.shape[1])


def swap_table(t):
    # Gain deltas at the current order. Precompute all 16 x 24 x 6 distinct cells.
    pi = orders(t.n)
    a, b = comparisons(t.n)
    lut = np.empty((len(t.reward), len(pi), len(a)))
    for k, (i, j) in enumerate(zip(a, b, strict=True)):
        swap = np.where(pi == i, j, np.where(pi == j, i, pi))
        index = (swap[:, None] == pi).all(2).argmax(1)
        lut[:, :, k] = abs(t.reward - t.reward[:, index])
    return lut


@dataclass(frozen=True)
class Method:
    name: str
    dim: int
    target: str = ""

    @property
    def key(self):
        return f"{self.name}-{self.target}-{self.dim}"

    @property
    def quadratic(self):
        return self.name in ("Square", "Haar", "Balanced")

    @property
    def report(self):
        return 3 if self.name == "Pinned" else self.dim


def methods(dataset):
    specs = []
    n = {"truth": 4, "oasst": 3, "cifar": 10}[dataset]
    for name in DATASETS[dataset]:
        r = task(name, n).rank
        specs.extend(Method("Square", k, name) for k in range(max(1, r - 2), r + 2))
    if dataset == "truth":
        specs.extend([Method("JointCE", 16), Method("ListNet", 4)])
        specs.extend(Method("Lambda", 4, name) for name in DATASETS[dataset])
    elif dataset == "oasst":
        specs.extend([Method("JointCE", 6), Method("BT", 3)])
    else:
        specs.extend(
            [Method("CE", 10), Method("OVA", 10), Method("BEP", 4), Method("Probe", 3), Method("Pinned", 1)]
        )
    for target in DATASETS[dataset]:
        specs.append(Method("Haar", task(target, n).rank - 1, target))
    if dataset == "cifar":
        specs.append(Method("Balanced", 8, "Mode"))
    return specs


def sketches(t, p, ix):
    for d, (a, b) in codes(t, p, np.random.default_rng(183 + ix)).items():
        yield Method("Square", d, t.name), a, b
    basis = [codes(t, p, np.random.default_rng([661, ix, seed]), "random")[t.rank - 1] for seed in SEEDS]
    a, b = [np.stack(block) for block in zip(*basis, strict=True)]
    yield Method("Haar", t.rank - 1, t.name), a, b
    if t.name == "Mode":
        assert t.n == 10
        q = np.linalg.qr(np.c_[np.ones(t.n), (-1.0) ** np.arange(t.n)], mode="complete")[0][:, 2:]
        rms = np.mean((p @ q) ** 2, axis=0) ** 0.5
        yield Method("Balanced", t.rank - 1, t.name), q / rms, q.T * rms[:, None]


def prepare(name):
    original = np.load(name + ".npz")
    labels, split, ids = [original[k] for k in ("labels", "split", "ids")]
    fit = split == 0
    if name == "cifar":
        hard = np.load("hard.npy")
        labels = np.vstack([labels, np.eye(10, dtype=int)[hard]])
        ids = np.r_[ids, len(ids) + np.arange(len(hard))]
        split = np.r_[split, np.full(len(hard), 3)]
        fit = split == 0
    raw, x = features(name, labels, fit)
    xtrain, label = augmented(x[fit], labels[fit])
    test = {"ids": ids[~fit], "split": split[~fit], "x": flatten(x[~fit]), "raw": raw[~fit]}
    train = {"x": xtrain, "label": label}
    if name == "cifar":
        train["top"] = np.argsort(-raw[fit], axis=1, kind="stable")[:, :2]
    elif name == "truth":
        train["joint"] = test["joint"] = joint(4)
    else:
        train["joint"] = test["joint"] = orders(3)
    for ix, target in enumerate(DATASETS[name]):
        t = task(target, label.shape[1])
        p = t.observed(label)
        if name == "truth":
            train[target + "_swap"] = swap_table(t)
        # Preserve both factors: a repeated singular value can change basis across BLAS builds.
        for spec, a, b in sketches(t, p, ix):
            train[spec.key] = p @ a
            test[spec.key] = b
            test["code-" + spec.key] = a
    print(name, "train data", xtrain.shape, "evaluation", test["x"].shape)
    np.savez(name + ".fit.npz", **train)
    np.savez(name + ".eval.npz", **test)


if __name__ == "__main__":
    for dataset in DATASETS:
        prepare(dataset)
