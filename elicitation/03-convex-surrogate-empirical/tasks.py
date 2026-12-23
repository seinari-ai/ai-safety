"""One source of truth for the finite decisions, quadratic losses, and links."""

from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import comb

import numpy as np

NAMES = ("NDCG", "MAP", "MRR", "Borda", "Kemeny", "Mode")


def orders(n):
    return np.array(list(permutations(range(n))))


def comparisons(n):
    return np.array(list(combinations(range(n), 2))).T


def joint(n):
    return np.array(list(product(range(2), repeat=n)))


@dataclass(frozen=True)
class Task:
    name: str
    n: int
    reward: np.ndarray  # outcome by action
    rank: int

    @property
    def centered(self):
        return self.reward - self.reward.mean(axis=1, keepdims=True)

    def __post_init__(self):
        assert np.linalg.matrix_rank(self.centered, tol=1e-10) == self.rank
        assert np.abs(self.centered.mean(axis=0)).max() < 2e-14

    def observed(self, label):
        if self.name == "Mode":
            return label / label.sum(axis=-1, keepdims=True)
        if self.name in ("Borda", "Kemeny"):
            a, b = comparisons(self.n)
            wins = label[..., a] < label[..., b]
            return np.stack([wins, ~wins], axis=-1).reshape(*label.shape[:-1], -1) / len(a)
        code = label @ (2 ** np.arange(self.n - 1, -1, -1))
        return np.eye(2**self.n)[code]

    def action(self, score):
        # Per-item scores. Joint and projected reports use their own decoders.
        if self.name in ("Borda", "Mode"):
            return score.argmax(-1)
        sort = np.argsort(-score, axis=-1, kind="stable")
        return (sort[..., None, :] == orders(self.n)).all(-1).argmax(-1)


def task(name, n):
    if name == "Mode":
        return Task(name, n, np.eye(n), n - 1)
    order = orders(n)
    if name in ("Borda", "Kemeny"):
        a, b = comparisons(n)
        winners = np.stack([a, b], axis=-1).ravel()
        if name == "Borda":
            # Conditional win rate under uniform edges; pair contrasts keep each edge mass fixed.
            net = np.eye(n)[winners] - np.eye(n)[np.stack([b, a], axis=-1).ravel()]
            return Task(name, n, 0.5 + net * n / 4, n - 1)
        pos = order.argsort(1)
        favor = pos[:, a] < pos[:, b]
        reward = np.stack([favor, ~favor], axis=-1).reshape(len(order), -1).T.astype(float)
        return Task(name, n, reward, comb(n, 2))
    hit = joint(n)[:, order]
    rank = np.arange(1, n + 1)
    if name == "NDCG":
        disc = 1 / np.log2(rank + 1)
        gain = hit @ disc
        ideal = np.maximum(1, gain.max(axis=1, keepdims=True))
        return Task(name, n, gain / ideal, n - 1)
    if name == "MAP":
        ap = (hit.cumsum(axis=-1) * hit / rank).sum(axis=-1) / np.maximum(1, hit.sum(axis=-1))
        return Task(name, n, ap, n + comb(n, 2) - 2)
    if name == "MRR":
        return Task(name, n, (hit / rank).max(axis=-1), 2**n - (n + 1))
    raise ValueError(name)


def haar(gen, n):
    q, r = np.linalg.qr(gen.normal(size=(n, n)))
    return q * np.sign(np.diag(r))


def codes(t, train_p, gen, frame="fit"):
    """E[A_y] minimizes squared loss, B decodes its centered action scores.

    Fit the leading RIGHT singular vectors of the training advantages (no
    intercept). This minimizes sum of squared action-score reconstruction
    errors at each d. Under random compression, rotate the informative
    outcome subspace instead. Standardization is fit per retained coordinate.
    """
    d, r = t.centered, t.rank
    if frame == "fit":
        _, s, v = np.linalg.svd(train_p @ d, full_matrices=False)
        assert s[r - 1] > 1e-10, (t.name, s)
        a, b = d @ v[:r].T, v[:r]
    elif frame == "random":
        u = np.linalg.svd(d, full_matrices=False)[0]
        a = u[:, :r] @ haar(gen, r)
        b = a.T @ d
    else:
        raise ValueError(frame)
    rms = np.mean((train_p @ a) ** 2, axis=0) ** 0.5
    assert (rms > 0).all()
    a, b = a / rms, b * rms[:, None]
    assert np.max(np.abs(a @ b - d)) < 1e-10
    ext = haar(gen, r + 1)[:r]
    return {**{k: (a[:, :k], b[:k]) for k in range(max(1, r - 2), r + 1)}, r + 1: (a @ ext, ext.T @ b)}


def probe_link(z, n):
    """Exact physical units from ConvexReports.Probe.link; −1 means reject."""
    m, h, r = np.moveaxis(z, -1, 0)
    h = np.maximum(h, 0)
    signed = np.abs(r) >= 0.5
    v = m - np.where(signed, np.where(r >= 0, h, -h), 0)
    label = np.clip(np.rint(v / 32), 0, n - 1).astype(int)
    near = np.abs(v - 32 * label) < np.where(signed, 8, 2)
    return np.where(near & (signed | (h < 2)), label, -1)


def probe_cost(z, n):
    m, h, r = [x[..., None] for x in np.moveaxis(z, -1, 0)]
    d = m - 32 * np.arange(n)
    big = np.maximum(np.abs(d), h)
    return 8 * big + 2 * np.maximum(2 * big + np.abs(r) - 8, h + np.abs(d - r)) - 5 * h


def bep_codes(n):
    return 2 * joint((n - 1).bit_length())[:n] - 1
