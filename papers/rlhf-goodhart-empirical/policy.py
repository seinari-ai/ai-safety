"""Finite reference policies. Concatenated prompt×seed rows, without padded actions."""
from math import comb

import numpy as np
from scipy.special import xlogy

from data import DRAWS

NS = 2 ** np.arange(10)
BETAS = np.r_[0., 2. ** np.arange(-4, 8), np.inf]
CAPS = np.r_[0., 2. ** np.arange(-3, 4)]
# Given m eligible draws among M, probability all n random positions are eligible.
SUBSETS = np.array([[comb(m, int(n)) / comb(DRAWS, int(n)) for m in range(DRAWS + 1)] for n in NS])


class Banks:
    def __init__(self, counts, q, gold, rm):
        self.q, self.gold, self.rm = q, gold, rm
        self.start = np.r_[0, np.cumsum(counts)[:-1]]
        self.row = np.repeat(np.arange(len(counts)), counts)
        assert len(q) == len(self.row) and (q > 0).all()
        np.testing.assert_allclose(self.total(q), 1., atol=2e-13, rtol=0)

    def total(self, x):
        return np.add.reduceat(x, self.start, axis=-1)

    def metrics(self, p):
        assert np.isfinite(p).all() and p.min() >= -1e-13
        np.testing.assert_allclose(self.total(p), 1., atol=2e-12, rtol=0)
        return np.stack([self.total(p * self.gold), self.total(p * self.rm),
                         self.total(xlogy(p, p / self.q))], axis=-1)

    def blocks(self, score):
        return Blocks(self, score)

    def tilt(self, score):
        return Tilt(self, score)


class Blocks:
    """Aggregate exact score ties, keep the conditional reference within each block."""
    def __init__(self, banks, score):
        self.b = banks
        order = self.order = np.lexsort((score, banks.row))
        begin = np.r_[True, np.diff(score[order]) != 0]
        begin[banks.start] = True
        self.first = np.flatnonzero(begin)
        self.index = np.cumsum(begin) - 1
        self.q = np.add.reduceat(banks.q[order], self.first)
        self.s = score[order[self.first]]
        self.r = np.add.reduceat((banks.q * banks.gold)[order], self.first) / self.q
        self.start = self.index[banks.start]
        self.row = banks.row[order[self.first]]

    def bon(self, subsets):
        # Use a local cumsum for each bank: a global prefix can erase rare tail masses.
        cdf = np.concatenate([np.cumsum(x) for x in np.split(self.q, self.start[1:])])
        cdf[np.r_[self.start[1:], len(cdf)] - 1] = 1.
        if subsets:
            m = np.rint(DRAWS * cdf).astype(int)
            np.testing.assert_array_equal(m, DRAWS * cdf)
            high = SUBSETS[:, m]
        else:
            high = cdf[None, :] ** NS[:, None]
        below = np.roll(high, 1, axis=1)
        below[:, self.start] = 0
        p = np.empty((len(NS), len(self.order)))
        p[:, self.order] = ((high - below) / self.q)[:, self.index] * self.b.q[self.order]
        return p


class Tilt:
    def __init__(self, banks, score):
        self.b = banks
        self.d = score - np.maximum.reduceat(score, banks.start)[banks.row]
        self.top = banks.q * (self.d == 0)
        z = banks.total(self.top)
        self.top /= z[banks.row]
        self.limit = np.maximum(0., -np.log(z))

    def at(self, beta):
        if beta == np.inf:
            return self.top
        weight = self.b.q * np.exp(self.d * beta)
        return weight / self.b.total(weight)[self.b.row]

    def cap(self, k):
        """Bisection in beta, bracketing every interior bank independently."""
        b = self.b
        target = np.broadcast_to(k, self.limit.shape)
        assert (target >= 0).all()
        saturated = self.limit <= target
        interior = (target > 0) & ~saturated
        if not np.any(interior):
            return np.where(target[b.row] == 0, b.q, self.top)

        def evaluate(beta):
            x = self.d * beta[b.row]
            weight = b.q * np.exp(x)
            z = b.total(weight)
            return weight / z[b.row], b.total(weight * x) / z - np.log(z)

        hi = np.ones(len(target))
        lo = np.zeros_like(hi)
        while True:
            _, kl = evaluate(hi)
            below = interior & (kl < target)
            if not below.any():
                break
            lo[below] = hi[below]
            hi[below] *= 2
            assert np.isfinite(hi).all()
        for _ in range(43):
            mid = (hi + lo) * .5
            _, kl = evaluate(mid)
            below = kl < target
            lo = np.where(below, mid, lo)
            hi = np.where(below, hi, mid)
        p = np.where(saturated[b.row], self.top, evaluate(lo)[0])
        p = np.where(target[b.row] == 0, b.q, p)
        np.testing.assert_allclose(b.total(xlogy(p, p / b.q)), np.minimum(self.limit, target),
                                   atol=2e-10, rtol=0)
        return p
