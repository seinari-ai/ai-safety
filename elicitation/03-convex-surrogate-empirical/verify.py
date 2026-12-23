"""Re-evaluate the study endpoints and check the exact certificates from stored evidence."""

from fractions import Fraction
from pathlib import Path

import numpy as np
import pandas as pd

from analysis import certify
from cliff import DESIGNS
from compare import RESULTS, SOURCES, load_eval, metrics
from tasks import NAMES, probe_cost, probe_link, task
from transforms import DATASETS, RATES, SEEDS, STEPS, methods


def read(name):
    return pd.read_csv(RESULTS / (name + ".tsv"), sep="\t")


def controlled():
    f = read("cliff")
    assert len(f) == len(NAMES) * DESIGNS * 2 * 2 * 4 * 2 * 2
    keys = ["task", "seed", "geometry", "frame", "d", "model", "sample"]
    assert not f.duplicated(keys).any()
    exact = f.query("model=='matched' and d>=r")
    assert exact.errors.sum() == 0 and exact.mse.max() < 1e-20
    failures = f.query("model=='blind' and geometry=='utility' and frame=='fit' and sample=='stress' and d==r")
    print("Exact features at d>=r:", exact.errors.sum(), "misses /", exact.n.sum())
    print("Fitted stress MLP at r:", failures.errors.sum(), "misses /", failures.n.sum())
    subset = f.query("sample=='stress' and d<r")
    assert subset.collision.max() < 1e-10 and subset.min_shared_scaled.min() >= 0.88 / 2.12 - 1e-10
    assert np.allclose(f.oracle - f.gain, f.regret, atol=1e-12, rtol=0)
    sel = read("stress").query("model=='blind' and frame=='fit' and sample=='stress' and geometry=='utility'")
    assert set(sel.task) == set(NAMES) and (sel.positive == DESIGNS).all()
    assert np.allclose(sel.six_p, len(NAMES) / 2**DESIGNS, atol=1e-13, rtol=0)


def actual():
    heads = read("heads")
    grid = read("selection")
    assert not heads.duplicated(["task", "method", "d"]).any()
    assert len(heads) == 63 and len(grid) == 455
    assert sum(len(methods(k)) for k in DATASETS) * len(SEEDS) * len(RATES) == 420
    with np.load(RESULTS / "decisions.npz") as saved:
        for row in heads.itertuples():
            selected = grid[(grid.task == row.task) & (grid.method == row.method) & (grid.d == row.d)]
            assert len(selected) == (1 if row.method == "Frozen" else len(RATES) * len(STEPS))
            assert row.dev == selected.dev.max()
            z = load_eval(row.dataset)
            y = z["label"][z["split"] == 2]
            reject = row.task == "Reject"
            t = task("Mode" if reject else row.task, y.shape[1])
            prefix = f"{row.task}-{row.method}-{row.d}-"
            a = saved[prefix + "decision"]
            assert a.shape == (row.runs, row.n)
            assert a.min() >= -int(reject) and a.max() < t.reward.shape[1]
            met, gain, oracle = metrics(t, y, a, reject)
            for name, values in [("metric", met), ("utility", gain)]:
                assert np.array_equal(saved[prefix + name], values)
            assert abs(met.mean() - row.metric) < 1e-9
            assert abs((oracle - gain).mean() - row.gap) < 1e-9
        np.testing.assert_equal(
            saved["Reject-Pinned-3-decision"], np.broadcast_to(saved["Mode-Frozen-10-decision"], (5, 3000))
        )
        assert not (saved["Mode-Square-8-decision"] == 4).any()
        z = load_eval("cifar")
        labels = z["label"][z["split"] == 3].argmax(1)
        assert np.all(np.bincount(labels) == 200)
        for row in read("external").itertuples():
            pred = saved[f"Mode-{row.method}-{row.d}-external"]
            assert abs((pred == labels).mean() - row.accuracy) < 1e-9
            for c in range(10):
                assert abs((pred[:, labels == c] == c).mean() - getattr(row, f"class{c}")) < 1e-9
    print(len(heads), "held-out rows,", len(grid), "dev entries, all decisions rescored")


def certs():
    z = load_eval("cifar")
    labels = z["label"][z["split"] == 2]
    b = z["Square-Mode-8"]
    with np.load(RESULTS / "probe-optima.npz") as z:
        q, x, y, ix = (z[k] for k in ("counts", "x", "twice_dual", "index"))
    assert np.array_equal(q[ix], labels)
    obj = certify(q, x, y)
    reports = x[:, :3]
    assert np.allclose((probe_cost(reports, 10) * q).sum(1) / q.sum(1), obj, atol=1e-10, rtol=0)
    # Compare twice the utility numerator, so ties count exactly.
    score = np.c_[2 * q, q.sum(1)]
    a = probe_link(reports, 10)
    assert np.array_equal(score.max(1), score[np.arange(len(a)), a])
    w = {row.label: Fraction(int(row.numerator), int(row.denominator)) for row in read("deer").itertuples()}
    assert set(w) == set(range(10)) - {4} and sum(w.values()) == 1 and min(w.values()) > 0
    for row in b:
        assert sum(Fraction(float(row[i])) * v for i, v in w.items()) == Fraction(float(row[4]))
    print(len(q), "exact LP certificates,", len(labels), "laws; exact interior-column identity checked")


def compare_to_archive():
    src = Path(__file__).resolve().parent
    for path in sorted((src / "weights").glob("*.eval.npz")):
        with np.load(path) as z:
            assert "label" not in z.files, f"Third-party labels must not be shipped in {path.name}"
    if not SOURCES.samefile(src / "weights"):
        ref_weights = sorted((src / "weights").glob("*.npz"))
        assert [p.name for p in ref_weights] == sorted(p.name for p in SOURCES.glob("*.npz"))
        for p in ref_weights:
            assert p.read_bytes() == (SOURCES / p.name).read_bytes(), f"Changed training artifact: {p.name}"
        print("Training artifacts reproduced byte for byte:", len(ref_weights))
    ref = src / "results"
    assert not list(ref.glob("*.npz")), "Per-example decision/certificate .npz archives must not be shipped"
    assert {p.name for p in ref.iterdir()} == {p.name for p in RESULTS.glob("*.tsv")}
    for path in sorted(ref.glob("*.tsv")):
        expected = pd.read_csv(path, sep="\t")
        pd.testing.assert_frame_equal(read(path.stem), expected, check_exact=False, rtol=1e-4, atol=1e-4)
    for name in ("decisions.npz", "probe-optima.npz"):
        assert (RESULTS / name).is_file(), f"Missing runtime-generated {name}"
    print(
        "Verified match (tol 1e-4):",
        len(list(ref.glob("*.tsv"))),
        "tables; runtime decisions.npz and probe-optima.npz generated and verified",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization: the checks must execute")
    controlled()
    actual()
    certs()
    compare_to_archive()
