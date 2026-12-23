"""CPU replay: choose on development data, score held-out decisions and paired contrasts."""

from pathlib import Path

import numpy as np
import pandas as pd
from scipy.optimize import isotonic_regression
from scipy.special import softmax

from tasks import bep_codes, probe_link, task
from transforms import DATASETS, RATES, SEEDS, STEPS, Method, methods

SOURCES = Path("weights")
LABELS = Path("labels")
RESULTS = Path("results")


def load_eval(name):
    with np.load(SOURCES / f"{name}.eval.npz") as f:
        data = dict(f)
    if "label" in data:
        raise ValueError(f"{name}.eval.npz must not contain third-party labels")
    with np.load(LABELS / f"{name}.npz") as f:
        assert np.array_equal(f["ids"], data["ids"]), f"ID mismatch for {name}"
        assert np.array_equal(f["split"], data["split"]), f"Split mismatch for {name}"
        data["label"] = f["label"]
    return data


def margin(scores):
    ab = np.partition(scores, -2, axis=-1)[..., -2:]
    return ab[..., 1] - ab[..., 0]


def physical(method, z, raw):
    if method == "Probe":
        return z * np.array([32, 32, 4]) + np.array([144, 0, 0])
    assert method == "Pinned"
    a, b = np.argsort(-raw, axis=-1, kind="stable")[:, :2].T
    return np.stack(np.broadcast_arrays(16 * (a + b), 16 * abs(a - b), 4 * z[..., 0] * np.sign(b - a)), axis=-1)


def decisions(t, s, z, data, reject):
    name = s.name
    if name in ("Probe", "Pinned"):
        q = physical(name, z, data["raw"])
        a = probe_link(q, t.n)
        return a, abs(q[..., 2])
    if name == "BEP":
        strength = abs(z).min(-1)
        codes = (np.sign(z)[..., None, :] == bep_codes(t.n)).all(-1)
        return np.where((strength > 0.5) & codes.any(-1), codes.argmax(-1), -1), strength
    if s.quadratic:
        score = z @ data[s.key]
        if t.name == "Mode":
            score += 1 / t.n
        action = score.argmax(-1)
    elif name == "JointCE":
        score = softmax(z, axis=-1) @ (t.observed(data["joint"]) @ t.reward)
        action = score.argmax(-1)
    else:
        action = t.action(z)
        score = softmax(z, axis=-1) if t.name == "Mode" and name != "OVA" else z
    if reject:
        strength = score.max(-1)
        return np.where(strength > (0 if name == "OVA" else 0.5), action, -1), strength
    return action, margin(score)


def metrics(t, labels, action, reject):
    scores = t.observed(labels) @ t.reward
    if reject:
        scores = np.c_[scores, np.full(len(labels), 0.5)]
    utility = scores[np.arange(len(labels)), action]
    best = scores.max(-1)
    # A complete order has one Borda winner. Also retain the actual net-wins objective.
    target = (utility >= best - 1e-12).astype(float) if t.name == "Borda" else utility
    return target, utility, best


def confidence(x, y, dev, test, action):
    # Fit margins separately within seed. Rejection pays a known 0.5.
    out = np.full((x.shape[0], test.sum()), 0.5)
    for i, (feature, gain, a) in enumerate(zip(x, y, action, strict=True)):
        use = dev & (a >= 0)
        accept = a[test] >= 0
        if not accept.any():
            continue
        if not use.any():
            raise ValueError("cannot calibrate unseen acceptance")
        grid, ix, count = np.unique(feature[use], return_inverse=True, return_counts=True)
        means = np.bincount(ix, weights=gain[use]) / count
        mapped = isotonic_regression(means, weights=count).x
        out[i, accept] = np.interp(feature[test][accept], grid, mapped)
    return out


def ece(pred, gain):
    bins = np.clip((pred * 10).astype(int), 0, 9)
    return np.mean(
        [
            abs(np.bincount(b, weights=e, minlength=10)).sum() / len(e)
            for b, e in zip(bins, pred - gain, strict=True)
        ]
    )


def logits(data, fitted, specs):
    assert list(fitted["keys"]) == [s.key for s in specs]
    x = data["x"]
    blocks = {}
    for j, lr in enumerate(RATES):
        for step in STEPS:
            a, b, c, d = [fitted[f"{j}_{step}_w{k}"] for k in range(4)]
            z = np.maximum(x @ a + b, 0) @ c + d
            assert np.isfinite(z).all()
            blocks[lr, step] = z.reshape(len(specs), len(SEEDS), len(x), -1)
    for k, s in enumerate(specs):
        yield s, [(lr, step, z[k, :, :, : s.dim]) for (lr, step), z in blocks.items()]
    yield Method("Frozen", data["raw"].shape[1]), [(0.0, 0, data["raw"][None])]


def candidates(name):
    data = load_eval(name)
    dev, test, external = (data["split"] == k for k in (1, 2, 3))
    assert (dev | test | external).all() and len(np.unique(data["ids"])) == len(dev)
    n = data["label"].shape[1]
    tasks = [(task(t, n), False) for t in DATASETS[name]]
    if name == "cifar":
        tasks.append((task("Mode", n), True))
    with np.load(SOURCES / f"{name}.weights.npz") as fitted:
        for s, blocks in logits(data, fitted, methods(name)):
            for t, reject in tasks:
                if (s.target and s.target != t.name) or (not reject and s.name in ("Probe", "Pinned", "BEP")):
                    continue
                meta = {
                    "dataset": name,
                    "task": "Reject" if reject else t.name,
                    "method": s.name,
                    "d": s.report,
                    "r": np.nan if reject else t.rank,
                    "head": 0 if s.name == "Frozen" else 65 * s.dim,
                    "trained": 0 if s.name == "Frozen" else 2112 + 65 * s.dim,
                }
                contenders = []
                for lr, step, z in blocks:
                    action, strength = decisions(t, s, z, data, reject)
                    target, gain, best = metrics(t, data["label"], action, reject)
                    selection = {**meta, "lr": lr, "step": step, "dev": target[:, dev].mean()}
                    contenders.append((selection, action, strength, target, gain, best, z))
                sel, act, strength, target, gain, best, z = max(contenders, key=lambda row: row[0]["dev"])
                conf = confidence(strength, target, dev, test, act)
                y = target[:, test]
                kept = act[:, test] >= 0
                result = {
                    **sel,
                    "n": test.sum(),
                    "runs": len(y),
                    "metric": y.mean(),
                    "utility": gain[:, test].mean(),
                    "oracle": best[test].mean(),
                    "gap": (best[test] - gain[:, test]).mean(),
                    "seed_sd": y.mean(1).std(ddof=1) if len(y) > 1 else np.nan,
                    "coverage": kept.mean(),
                    "accepted": y[kept].mean() if kept.any() else np.nan,
                    "ece": ece(conf, y),
                    "rmse": np.sqrt(((conf - y) ** 2).mean()),
                }
                evidence = {"metric": y, "utility": gain[:, test], "decision": act[:, test], "confidence": conf}
                if s.name in ("Pinned", "Probe"):
                    evidence["physical"] = physical(s.name, z[:, test], data["raw"][test])
                if external.any() and not reject:
                    evidence["external"] = act[:, external]
                yield result, [c[0] for c in contenders], evidence


def boot(gap, seed):
    gen = np.random.default_rng(seed)
    x = np.concatenate([gap[gen.integers(len(gap), size=(250, len(gap)))].mean(1) for _ in range(20)])
    return np.quantile(x, [0.025, 0.975])


def contrasts(rows, evidence):
    for i, (name, group) in enumerate(rows.groupby("task", sort=False)):
        refs = group[~group.method.isin(["Square", "Haar", "Balanced", "Pinned", "Probe"])]
        ref = refs.loc[refs.dev.idxmax()]
        if name == "Reject":
            pairs = [(a, ref) for a in group[group.method.isin(["Probe", "Pinned"])].itertuples()]
        else:
            sq = group[group.method == "Square"].set_index("d", drop=False)
            r = int(ref.r)
            pairs = [(sq.loc[r], ref), (sq.loc[r], sq.loc[r - 1])]

        def values(row, name=name):
            return evidence[f"{name}-{row.method}-{row.d}-metric"].mean(0)

        for a, b in pairs:
            delta = values(a) - values(b)
            lo, hi = boot(delta, i + 482)
            yield {
                "task": name,
                "head": a.method,
                "d": a.d,
                "versus": b.method,
                "other_d": b.d,
                "delta": delta.mean(),
                "lo": lo,
                "hi": hi,
                "n": len(delta),
            }


def shift(rows, evidence):
    data = load_eval("cifar")
    y = data["label"][data["split"] == 3].argmax(1)
    assert len(y) == 2000

    def correct(method, d):
        return evidence[f"Mode-{method}-{d}-external"] == y

    fitted = correct("Square", 8).mean(0)
    balanced = correct("Balanced", 8).mean(0)
    for row in rows[rows.task == "Mode"].itertuples():
        acc = correct(row.method, row.d).mean(0)
        lo, hi = boot(acc - fitted, 7331)
        blo, bhi = boot(balanced - acc, 7331)
        deerlo, deerhi = boot((acc - fitted)[y == 4], 7331)
        yield {
            "method": row.method,
            "d": row.d,
            "n": len(y),
            "accuracy": acc.mean(),
            "delta_vs_fit8": (acc - fitted).mean(),
            "lo": lo,
            "hi": hi,
            "balanced_minus_this": (balanced - acc).mean(),
            "blo": blo,
            "bhi": bhi,
            "deer_lo_vs_fit8": deerlo,
            "deer_hi_vs_fit8": deerhi,
            **{f"class{c}": acc[y == c].mean() for c in range(10)},
        }


def write(rows, name):
    frame = pd.DataFrame(rows)
    frame.to_csv(RESULTS / (name + ".tsv"), sep="\t", index=False, float_format="%.10g")
    return frame


def main():
    RESULTS.mkdir(exist_ok=True)
    rows, dev, evidence = [], [], {}
    for dataset in DATASETS:
        for result, grid, predictions in candidates(dataset):
            rows.append(result)
            dev.extend(grid)
            prefix = f"{result['task']}-{result['method']}-{result['d']}-"
            evidence.update({prefix + k: v for k, v in predictions.items()})
    frame = write(rows, "heads")
    write(dev, "selection")
    paired = write(list(contrasts(frame, evidence)), "paired")
    external = write(list(shift(frame, evidence)), "external")
    print(external.round(5).to_string(index=False))
    np.savez_compressed(RESULTS / "decisions.npz", **evidence)
    print(
        frame[["task", "method", "d", "dev", "metric", "gap", "ece", "coverage"]].round(4).to_string(index=False)
    )
    print(paired.round(5).to_string(index=False))


if __name__ == "__main__":
    main()
