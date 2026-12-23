"""Positive-law stress design, exact conditional checks, and CPU weight replay."""

import csv
import sys
from pathlib import Path

import numpy as np

from tasks import NAMES, codes, haar, task

N_TRAIN = 2048
N_TEST = 2048
PAIRS = 64
DESIGNS = 20


def sphere(gen, n, r):
    z = gen.standard_normal((n, r))
    return z / np.linalg.norm(z, axis=1, keepdims=True)


def latent(t, seed):
    gen = np.random.default_rng([137, NAMES.index(t.name), seed])
    mix = haar(gen, 32)[: t.rank]

    def regular(n):
        return sphere(gen, n, t.rank) * gen.uniform(0.5, 1, (n, 1))

    return gen, mix, regular(N_TRAIN), regular(N_TEST)


def archive(name):
    """Store all fitted coordinates, including QR/SVD choices that vary by BLAS."""
    t = task(name, 10 if name == "Mode" else 4)
    m, r = len(t.reward), t.rank
    u, s, _ = np.linalg.svd(t.centered, full_matrices=False)
    data = {}
    for seed in range(DESIGNS):
        for geom in ("utility", "mass"):
            gen, mix, train, _ = latent(t, seed)
            tangent = u[:, :r]
            if geom == "utility":
                tangent = tangent * (s[r - 1] / s[:r])
            delta = tangent.T * (0.85 / m)
            data[f"mix{seed}"] = mix
            data[geom] = delta
            for frame in ("fit", "random"):
                prefix = f"{seed}-{geom}-{frame}"
                basis = codes(t, 1 / m + train @ delta, gen, frame)
                for d, (a, b) in basis.items():
                    data[prefix + f"-a{d}"], data[prefix + f"-b{d}"] = a, b
                # Find the unseen direction from the training compression, never from test predictions.
                kernel = np.linalg.svd((delta @ basis[r - 1][0]).T)[2][-1]
                offsets = sphere(gen, PAIRS, r)
                offsets -= np.outer(offsets @ kernel, kernel)
                offsets /= np.linalg.norm(offsets, axis=1, keepdims=True)
                gain = delta @ t.centered
                # A nonzero shared component prevents a numerical tie at the projected optimum.
                radii = np.minimum(0.25, 0.06 * np.ptp(kernel @ gain) / np.ptp(offsets @ gain, axis=1))
                offset = offsets * radii[:, None]
                data[prefix + "-stress"] = (
                    np.vstack([offset + kernel, offset - kernel]) / np.tile(np.hypot(1, radii), 2)[:, None]
                )
    Path("weights").mkdir(exist_ok=True)
    np.savez_compressed(Path("weights") / f"{name}.design.npz", **data)


def member(t, seed, geometry, archive_data):
    m = len(t.reward)
    delta = archive_data[geometry]
    assert np.max(np.abs(delta.sum(1))) < 1e-12
    if t.name in ("Borda", "Kemeny"):
        assert np.abs(delta[:, ::2] + delta[:, 1::2]).max() < 1e-12
    _, _, z_train, z_test = latent(t, seed)
    mix = archive_data[f"mix{seed}"]

    def examples(z):
        p = 1 / m + z @ delta
        assert (p >= 0.14999 / m).all() and np.max(np.abs(p.sum(1) - 1)) < 1e-12
        x = np.where(z >= 0, z, 1.7 * z) @ mix * np.sqrt(32)
        observed = x @ mix.T
        phi = np.maximum(np.c_[observed, -observed], 0)
        return x, phi, p

    train, test = examples(z_train), examples(z_test)
    for frame in ("fit", "random"):
        prefix = f"{seed}-{geometry}-{frame}"
        basis = {
            d: (archive_data[prefix + f"-a{d}"], archive_data[prefix + f"-b{d}"])
            for d in range(t.rank - 2, t.rank + 2)
        }
        for d in (t.rank, t.rank + 1):
            assert np.max(np.abs(basis[d][0] @ basis[d][1] - t.centered)) < 1e-10
        stress = examples(archive_data[prefix + "-stress"])
        yield frame, basis, train, test, stress


def fits(name):
    tix = NAMES.index(name)
    t = task(name, 10 if name == "Mode" else 4)
    with np.load(Path("weights") / f"{name}.design.npz") as raw:
        design = dict(raw)
    for seed in range(DESIGNS):
        for j, geom in enumerate(("utility", "mass")):
            for frame, basis, train, test, stress in member(t, seed, geom, design):
                x, phi, p = train
                for d, (a, b) in basis.items():
                    meta = {"task": name, "seed": seed, "geometry": geom, "frame": frame, "d": d, "r": t.rank}
                    yield meta, seed * 2 + j, tix * 100 + seed, x, p @ a, phi, t, a, b, test, stress


def prepare(name):
    archive(name)
    data, dims, seeds, design, targets = {}, [], [], [], []
    for meta, ix, s, x, y, *_ in fits(name):
        data[ix] = x
        dims.append(meta["d"])
        seeds.append(s)
        design.append(ix)
        targets.append(np.pad(y, ((0, 0), (0, meta["r"] + 1 - meta["d"]))))
    assert list(data) == list(range(2 * DESIGNS))
    np.savez(
        name + ".panel.npz",
        x=np.array(list(data.values()), np.float32),
        y=np.array(targets, np.float32),
        dims=dims,
        seeds=seeds,
        design=design,
    )
    print(name, len(seeds), "fits prepared")


def predict(w, x):
    a, b, c, d = w
    return np.maximum(x.astype(np.float32) @ a + b, 0) @ c + d


def summarize(meta, scores, yhat, truth, link):
    pred = yhat @ link
    assert np.isfinite(yhat).all()
    action = np.argmax(pred, 1)
    utility = scores[np.arange(len(scores)), action]
    spread = np.ptp(scores, axis=1)
    assert (spread > 1e-12).all()
    gap = scores.max(1) - utility
    rel = gap / spread
    metrics = {
        "gain": utility.mean(),
        "oracle": scores.max(1).mean(),
        "spread": spread.mean(),
        "regret": gap.mean(),
        "scaled": rel.mean(),
        "q99": np.quantile(rel, 0.99),
        "worst": rel.max(),
        "errors": int((gap > 1e-12).sum()),
        "n": len(gap),
        "mse": np.mean((yhat - truth) ** 2),
    }
    if meta["sample"] == "stress":
        metrics["same"] = (action[:PAIRS] == action[PAIRS:]).mean()
        metrics["collision"] = np.max(np.abs(truth[:PAIRS] - truth[PAIRS:]))
        metrics["maxdiff"] = np.max(np.abs(yhat[:PAIRS] - yhat[PAIRS:]))
        # Best possible action when a pair must share one decision.
        metrics["shared_floor"] = scores.max(1).mean() - ((scores[:PAIRS] + scores[PAIRS:]) * 0.5).max(1).mean()
        all_regrets = (scores.max(1, keepdims=True) - scores) / spread[:, None]
        pair_floor = 0.5 * (all_regrets[:PAIRS] + all_regrets[PAIRS:]).min(1)
        metrics["min_shared_scaled"] = pair_floor.min()
        assert pair_floor.min() >= 0.88 / 2.12 - 1e-10
        if meta["d"] < meta["r"]:
            assert metrics["collision"] < 1e-10
    else:
        metrics.update(same="", collision="", maxdiff="", shared_floor="", min_shared_scaled="")
    return {**meta, **metrics}


def replay(name):
    with np.load(Path("weights") / f"{name}.weights.npz") as f:
        weights = [f[f"w{i}"] for i in range(4)]
        dims, seeds = f["dims"], f["seeds"]
    for ix, (meta, _, seed, _, y, phi, t, a, b, test, stress) in enumerate(fits(name)):
        dim = meta["d"]
        assert (seed, dim) == (seeds[ix], dims[ix])
        w = [q[ix] for q in weights]
        ls = np.linalg.lstsq(phi, y, rcond=None)[0]
        for sample, (x, relu, p) in [("ordinary", test), ("stress", stress)]:
            target = p @ a
            scores = p @ t.reward
            for net, pred in [("matched", relu @ ls), ("blind", predict(w, x)[:, :dim])]:
                yield summarize(dict(**meta, model=net, sample=sample), scores, pred, target, b)
    assert ix + 1 == len(dims)


def evaluate():
    Path("results").mkdir(exist_ok=True)
    with open("results/cliff.tsv", "w") as f:
        out = None
        for name in NAMES:
            rows = list(replay(name))
            if out is None:
                out = csv.DictWriter(f, list(rows[0]), delimiter="\t", lineterminator="\n")
                out.writeheader()
            out.writerows(rows)
            print(name, len(rows), "seed metrics")


if __name__ == "__main__":
    if sys.argv[1] == "prepare":
        for name in NAMES:
            prepare(name)
    elif sys.argv[1] == "replay":
        evaluate()
    else:
        raise ValueError(sys.argv)
