"""Audit the actual readout, the sharp gap threshold, and point-mass coverage."""

from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

from compare import load_eval, write
from tasks import joint, orders, task
from transforms import DATASETS, methods


def barycentric(b, target):
    """Solve exactly over the binary rationals encoded by the stored floats."""
    _, k = b.shape
    a = np.vstack([b, np.ones(k)])
    assert a.shape == (k - 1, k)
    ids = [i for i in range(k) if i != target] + [target]
    rows = [[Fraction(float(u)) for u in row] for row in a[:, ids]]
    for j in range(k - 1):
        pivot = max(range(j, k - 1), key=lambda i: abs(rows[i][j]))
        rows[pivot], rows[j] = rows[j], rows[pivot]
        scale = rows[j][j]
        assert scale
        rows[j] = [x / scale for x in rows[j]]
        for i in range(k - 1):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j], strict=True)]
    w = [row[-1] for row in rows]
    assert sum(w) == 1
    for row in a[:, ids]:
        assert sum(x * Fraction(float(v)) for x, v in zip(w, row[:-1], strict=True)) == Fraction(float(row[-1]))
    return dict(zip(ids[:-1], w, strict=True))


def worst_gap(proj):
    # Largest true top gap with a competing label at least as good after projection.
    n = len(proj)
    eq = np.r_[np.ones(n), 0][None]
    unit = np.eye(n)
    cost = -np.eye(n + 1)[-1]
    solutions = []
    for i in range(n):
        others = [j for j in range(n) if j != i]
        cap = np.c_[unit[others] - unit[i], np.ones(n - 1)]
        for j in others:
            rows = np.vstack([cap, np.r_[proj[:, i] - proj[:, j], 0]])
            sol = linprog(cost, A_ub=rows, b_ub=np.zeros(n), A_eq=eq, b_eq=[1], method="highs")
            assert sol.success and (rows @ sol.x <= 1e-8).all()
            solutions.append((-sol.fun, i, j))
    return max(solutions)


def main():
    rows = []
    margins = []
    for ds in DATASETS:
        z = load_eval(ds)
        for spec in methods(ds):
            if not spec.quadratic:
                continue
            t = task(spec.target, z["label"].shape[1])
            labels = {"truth": joint(4), "oasst": orders(3), "cifar": np.eye(10)}[ds]
            p = t.observed(labels)
            true = p @ t.reward
            b = z[spec.key]
            ab = z["code-" + spec.key] @ b
            for idx, proj in enumerate(ab.reshape(-1, *ab.shape[-2:])):
                u = p @ proj
                miss = (true.max(1, keepdims=True) - true > 1e-10) & (u.max(1, keepdims=True) - u < 1e-10)
                meta = {"task": t.name, "method": spec.name, "d": spec.dim, "r": t.rank, "frame": idx}
                rows.append({**meta, "atoms": len(p), "miss": miss.any(1).sum()})
                if ds != "cifar" or spec.dim not in (8, 9):
                    continue
                gap, first, rival = worst_gap(proj)
                y = z["label"][z["split"] == 2]
                y = y / y.sum(1, keepdims=True)
                top = np.sort(y)[:, -2:]
                safe = top[:, 1] - top[:, 0] > gap + 1e-8
                pred = (y @ proj).argmax(1)
                assert (pred[safe] == y[safe].argmax(1)).all()
                margins.append(
                    {**meta, "max_gap": gap, "first": first, "rival": rival, "above": safe.sum(), "n": len(y)}
                )
                if spec.name == "Balanced":
                    parity = (-1.0) ** np.arange(t.n)
                    np.testing.assert_allclose(proj, t.centered - np.outer(parity, parity) / t.n, atol=1e-12)
                    assert abs(gap - 1 / 7) < 1e-8
                    # At gap equality the same report occurs with distinct winners.
                    x = np.r_[1, 1, np.zeros(8)]
                    plus, minus = (x + (parity > 0)) / 7, (x + (parity < 0)) / 7
                    assert plus.argmax() == 0 and minus.argmax() == 1
                    assert np.allclose((plus - minus) @ z["code-" + spec.key], 0, atol=1e-12)
                if spec.name == "Square" and spec.dim == 8:
                    w = barycentric(b, 4)
                    assert min(w.values()) > 0
                    print("Deer column: exact convex weights", {i: round(float(x), 5) for i, x in w.items()})
                    write(
                        [
                            {
                                "label": i,
                                "weight": float(x),
                                "numerator": str(x.numerator),
                                "denominator": str(x.denominator),
                            }
                            for i, x in w.items()
                        ],
                        "deer",
                    )
    write(rows, "atoms")
    print(write(margins, "margin").round(5).to_string(index=False))


if __name__ == "__main__":
    main()
