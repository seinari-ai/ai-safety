"""Seed contrasts, conditional projection diagnostics, and full-plane Probe LP."""

import numpy as np
import pandas as pd
from scipy.optimize import linprog
from scipy.stats import binomtest

from cliff import DESIGNS
from compare import RESULTS, boot, load_eval, write
from tasks import probe_cost, probe_link, task
from transforms import DATASETS, methods


def controlled():
    data = pd.read_csv(RESULTS / "cliff.tsv", sep="\t")
    data["error"] = data.errors / data.n
    keys = ["task", "geometry", "frame", "model", "sample"]
    agg = data.groupby(keys + ["r", "d"], sort=False)
    assert (agg.size() == DESIGNS).all()
    write(
        agg[["regret", "scaled", "gain", "spread", "error", "mse", "same", "q99", "worst"]].mean().reset_index(),
        "curves",
    )
    rows = []
    for k, g in data.groupby(keys, sort=False):
        meta = dict(zip(keys, k, strict=True))
        wide = g.pivot(index="seed", columns="d", values="scaled")
        r = g.r.iloc[0]
        diff = (wide[r - 1] - wide[r]).to_numpy()
        lo, hi = boot(diff, 981)
        wins = (diff > 0).sum()
        prob = binomtest(wins, len(diff), alternative="greater").pvalue
        rows.append(
            {
                **meta,
                "r": r,
                "smaller": wide[r - 1].mean(),
                "exact": wide[r].mean(),
                "difference": diff.mean(),
                "lo": lo,
                "hi": hi,
                "positive": wins,
                "p": prob,
                "six_p": min(1.0, 6 * prob),
            }
        )
    res = write(rows, "stress")
    print(
        res.query("geometry=='utility' and frame=='fit' and sample=='stress' and model=='blind'").to_string(
            index=False
        )
    )


def projections():
    # Ask what the decoder would do if given the exact observed-law conditional minimum.
    # For text each record has a single observation: this is a hindsight diagnostic.
    rows = []
    for dataset in DATASETS:
        z = load_eval(dataset)
        labels = z["label"][z["split"] == 2]
        for spec in methods(dataset):
            if not spec.quadratic:
                continue
            t = task(spec.target, labels.shape[1])
            p = t.observed(labels)
            utility = p @ t.reward
            ab = z["code-" + spec.key] @ z[spec.key]
            pred = p @ ab
            if pred.ndim == 2:
                pred = pred[None]
            a = pred.argmax(-1)
            loss = utility.max(1) - utility[np.arange(len(labels)), a]
            if spec.dim >= t.rank:
                assert np.allclose(ab, t.centered, atol=1e-10, rtol=0) and loss.max() < 1e-10
            rows.append(
                {
                    "dataset": dataset,
                    "task": t.name,
                    "method": spec.name,
                    "d": spec.dim,
                    "r": t.rank,
                    "n": len(labels),
                    "frames": len(a),
                    "mean_misses": (loss > 1e-10).sum(1).mean(),
                    "regret": loss.mean(),
                    "max_regret": loss.max(),
                }
            )
    write(rows, "projection")


def plane(n):
    # Variables m,h,r, then H_y, W_y. Clip h by Probe.clip_R.
    eye = np.eye(3 + 2 * n, dtype=np.int64)
    m, h, r = eye[:3]
    mat, bound = [], []
    for i in range(n):
        height, w = eye[3 + i], eye[3 + n + i]
        e = 32 * i
        mat.extend(
            [
                m - height,
                -m - height,
                h - height,
                2 * height + r - w,
                2 * height - r - w,
                h + m - r - w,
                h - m + r - w,
            ]
        )
        bound.extend([e, -e, 0, 8, 8, e, -e])
    return np.array(mat + [-h]), np.array(bound + [0])


def certify(counts, x, twice_dual):
    # HiGHS supplies proposals. Check *integer* weak-duality equality.
    mat, bound = plane(counts.shape[1])
    n = counts.sum(1)
    c = np.c_[np.zeros_like(n), -5 * n, np.zeros_like(n), 8 * counts, 2 * counts]
    assert all(z.dtype == np.int64 for z in (counts, x, twice_dual, mat, bound, c))
    assert all(np.abs(z.astype(float)).max() < 10**6 for z in (counts, x, twice_dual, mat, bound, c))
    assert (x @ mat.T <= bound).all() and (twice_dual <= 0).all()
    assert np.array_equal(twice_dual @ mat, 2 * c)
    obj = (c * x).sum(1)
    assert np.array_equal(twice_dual @ bound, 2 * obj)
    return obj / n


def optimize_probe(counts):
    n = counts.shape[1]
    mat, bound = plane(n)
    uniq, inv = np.unique(counts.astype(np.int64), axis=0, return_inverse=True)
    opt, dual = [], []
    for row in uniq:
        p = row / row.sum()
        c = np.r_[0.0, -5.0, 0.0, 8 * p, 2 * p]
        sol = linprog(
            c,
            A_ub=mat[:-1],
            b_ub=bound[:-1],
            bounds=[(None, None), (0, None)] + [(None, None)] * (1 + 2 * n),
            method="highs",
        )
        if not sol.success:
            raise RuntimeError(sol.message)
        opt.append(sol.x)
        dual.append(2 * row.sum() * np.r_[sol.ineqlin.marginals, -sol.lower.marginals[1]])
    x, y = (np.rint(block).astype(np.int64) for block in (opt, dual))
    value = certify(uniq, x, y)
    np.savez_compressed(RESULTS / "probe-optima.npz", x=x, twice_dual=y, counts=uniq, index=inv)
    print("Vote tables", len(counts), "distinct count vectors", len(uniq))
    return x[inv, :3], value[inv]


def abstention():
    z = load_eval("cifar")
    sel = z["split"] == 2
    counts = z["label"][sel]
    raw = z["raw"][sel]
    q = counts / counts.sum(1, keepdims=True)
    n, k = q.shape
    optimum, value = optimize_probe(counts)
    outcome = np.c_[q, np.full(n, 0.5)]
    best = outcome.max(1)
    top = np.argsort(-raw, axis=1, kind="stable")[:, :2]
    restricted = np.maximum(0.5, np.take_along_axis(q, top, axis=1).max(1))
    rows = []
    with np.load(RESULTS / "decisions.npz") as pred:
        for name in ("LP", "Probe", "Pinned"):
            z = optimum[None] if name == "LP" else pred[f"Reject-{name}-3-physical"]
            action = probe_link(z, k)
            risk = (probe_cost(z, k) * q).sum(-1)
            gain = outcome[np.arange(n), action]
            regrets = best - gain
            excess = risk - value
            assert (regrets - excess).max() < 1e-7
            if name == "LP":
                assert np.abs(excess).max() < 1e-7 and regrets.max() < 1e-10
            else:
                assert np.array_equal(action, pred[f"Reject-{name}-3-decision"])
            rows.append(
                {
                    "method": name,
                    "n": regrets.size,
                    "utility": gain.mean(),
                    "gap": regrets.mean(),
                    "suboptimal": (regrets > 1e-10).sum(),
                    "coverage": (action >= 0).mean(),
                    "excess_C": excess.mean(),
                    "max_gap_minus_excess": (regrets - excess).max(),
                    "top2_oracle": restricted.mean(),
                }
            )
    print(write(rows, "probe").to_string(index=False))


if __name__ == "__main__":
    controlled()
    projections()
    abstention()
