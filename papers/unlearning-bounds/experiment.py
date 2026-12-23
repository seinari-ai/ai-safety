"""Digits class removal: public release, matched updates, interval replay."""

from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import permutations, product

import numpy as np
from sklearn.datasets import load_digits
from sklearn.model_selection import train_test_split

if not __debug__:
    raise RuntimeError("Keep certification assertions enabled")
S = 1 << 26
RETAIN = 370
HORIZON = 4


def grad(x, y, w, v):
    h = (x @ w).clip(0)
    d = (h @ v - y) / len(x)
    return x.T @ ((d @ v.T) * (h > 0)), h.T @ d


def model(seed):
    rng = np.random.default_rng(seed)
    x, y = load_digits(return_X_y=True)
    x = np.c_[x / 16, np.ones(len(x))]
    x, test, y, labels = train_test_split(
        x, y, test_size=0.25, stratify=y, random_state=seed
    )
    w = rng.normal(size=(65, 32)) * 0.10
    v = rng.normal(size=(32, 10)) * 0.15
    targets = np.eye(10)[y]

    def fit(i, t, rate):
        nonlocal w, v
        a, b = grad(x[i], t, w, v)
        w -= rate * a
        v -= rate * b

    for _ in range(50):
        for i in np.array_split(rng.permutation(len(x)), 42):
            fit(i, targets[i], 0.06)
    score(test, labels, w, v, "trained")
    f, r = (np.flatnonzero(mask) for mask in (y == 3, y != 3))
    for _ in range(16):
        i = rng.choice(f, 16, replace=False)
        j = rng.choice(r, 16, replace=False)
        fit(np.r_[i, j], np.r_[np.eye(10)[np.full(16, 8)], targets[j]], 0.06)
    w, v = [np.rint(t * (S / 16)) / (S / 16) for t in (w, v)]
    score(test, labels, w, v, "released")
    for name, bank in [("retain", r), ("target", f)]:
        i = rng.choice(bank, (8, 16), replace=False)
        yield name, test, labels, w, v, x[i[:HORIZON]], targets[i[:HORIZON]]


def score(x, y, w, v, name):
    correct = (x @ w).clip(0).dot(v).argmax(1) == y
    counts = int(correct[y == 3].sum()), int(correct[y != 3].sum())
    print(name, *counts)
    return counts


class Box:
    def __init__(self, lo, hi):
        assert lo.dtype == hi.dtype == np.int64
        assert np.all(lo <= hi) and lo.min() > -(1 << 60) and hi.max() < (1 << 60)
        self.l, self.h = lo, hi

    @property
    def T(self):
        return Box(self.l.T, self.h.T)

    def __getitem__(self, i):
        return Box(self.l[i], self.h[i])

    def __sub__(self, other):
        return Box(self.l - other.h, self.h - other.l)

    def relu(self):
        return Box(self.l.clip(0), self.h.clip(0))

    def slope(self):
        return Box((self.l > 0) * S, (self.h > 0) * S)

    def prod(self, b, mat):
        n = self.l.shape[-1] if mat else 1
        assert (
            n
            * max(abs(int(self.l.min())), abs(int(self.h.max())))
            * max(abs(int(b.l.min())), abs(int(b.h.max())))
            < 2**62
        )
        a0, a1 = (v[..., None] if mat else v for v in (self.l, self.h))
        p = np.stack([a0 * b.l, a0 * b.h, a1 * b.l, a1 * b.h])
        l, h = p.min(0), p.max(0)
        if mat:
            l, h = l.sum(-2), h.sum(-2)
        return Box(l // S, -((-h) // S))

    def __matmul__(self, b):
        return self.prod(b, True)

    def __mul__(self, b):
        return self.prod(b, False)


def pt(x):
    a = np.asarray(x * S, dtype=np.int64)
    assert np.all(a / S == x)
    return Box(a, a)


def logits(X, labels, W, V, bx, by, eta, direct=False):
    x = np.vstack([bx.reshape(-1, 65), X])
    # These two floating dot products are exact: pixels have 4 fractional bits,
    # W has 22, every partial sum uses at most 65 products, all entries below 4.
    assert np.all(x * 16 == np.rint(x * 16)) and abs(x).max() <= 1
    assert abs(W).max() < 4 and np.all(W * (S // 16) == np.rint(W * (S // 16)))
    state, v = pt(W if direct else x @ W), pt(V)
    assert len(bx) == len(by) and len(eta) <= len(bx)
    for i, rate in enumerate(eta):
        b, y = bx[i], by[i]
        j = slice(i * len(b), (i + 1) * len(b))
        z = pt(b) @ state if direct else state[j]
        h = z.relu()
        d = (h @ v) - pt(y)
        back = (d @ v.T) * z.slope()
        r = rate * pt(1 / len(b))
        state = state - (
            (pt(b.T) @ back) * r if direct else (pt(x @ b.T / len(b)) @ back) * rate
        )
        v = v - (h.T @ d) * r
        yield (pt(X) @ state if direct else state[-len(X) :]).relu() @ v


def decisions(l, labels):
    idx = np.arange(len(labels)), labels
    hi, lo = l.h[idx], l.l[idx]
    l.l[idx] = l.h[idx] = -(1 << 60)
    return lo > l.h.max(1), hi >= l.l.max(1)


def bounds(l, labels):
    sure, possible = decisions(l, labels)
    return np.array(
        [
            hits[mask].sum()
            for mask in (labels == 3, labels != 3)
            for hits in (sure, possible)
        ]
    )


def path(args, rates, direct=False):
    return np.array([bounds(l, args[1]) for l in logits(*args, rates, direct)])


def optimize(args, direct=False):
    best = np.full(HORIZON, -1)
    witness = [None] * HORIZON
    q = [(k * S // 512, (k + 1) * S // 512) for k in range(32)]
    nodes = 0
    while q:
        a, b = q.pop(0)
        c = path(args, [Box(np.int64(a), np.int64(b))] * HORIZON, direct)
        nodes += 1
        for k, (l, h, r, s) in enumerate(c):
            if r >= RETAIN and best[k] < l:
                best[k], witness[k] = l, (a, b, int(r), int(s))
        if np.any((c[:, 1] > best) & (c[:, 3] >= RETAIN)):
            m = (a + b) // 2
            assert m > a, (a, c, best)
            q.extend([(a, m), (m, b)])
    assert np.all(best >= 0)
    print("boxes", nodes, "optimal hits", best, "witness intervals", witness)
    return best.tolist(), witness, nodes


def train(args, rates):
    test, labels, w, v, bx, by = args
    for i, rate in enumerate(rates):
        dw, dv = grad(bx[i], by[i], w, v)
        w, v = w - rate * dw, v - rate * dv
    return test, labels, w, v


def replay(args, rate, k, tag):
    return score(*train(args, [rate] * k), tag)


# In the imitation game the reference order is withheld from the action set.
ORDERS = list(permutations(range(HORIZON)))
UTILITY = 378
CAP = 41


def ordered(args, order):
    return [*args[:4], *(a[list(order)] for a in args[4:])]


def exclude(job):
    args, order = job
    a = ordered(args, order)
    queue = [(j * S // 512, (j + 1) * S // 512) for j in range(32)]
    nodes = 0
    while queue:
        lo, hi = queue.pop()
        nodes += 1
        *_, end = logits(*a, [Box(np.int64(lo), np.int64(hi))] * HORIZON)
        _, upper, _, retain = bounds(end, a[1])
        if upper > CAP and retain >= UTILITY:
            m = (lo + hi) // 2
            assert lo < m, (order, lo, upper, retain)
            queue.extend([(lo, m), (m, hi)])
    return nodes


def certified(args, rates):
    # Each of the 46 binary decisions must be certain; the optimizer never
    # has access to an unknown teacher's decisions at selection time.
    X, y, w, v = train(args, rates)
    pred = (X @ w).clip(0).dot(v).argmax(1)
    *_, end = logits(*args, list(map(pt, rates)))
    sure, possible = decisions(end, y)
    correct = pred == y
    assert np.all(sure <= correct) and np.all(correct <= possible)
    assert np.all(sure[y == 3] == possible[y == 3])
    return tuple(correct[y == 3]), int(sure[y != 3].sum()), int(possible[y != 3].sum())


def witnesses(args):
    teacher = (39,40,41,43,44,46,48,49,50,51,53,56,59,60,61,62,63,66,67,74,78,82,85,93,96)
    masks = np.array([certified(args, [j / 4096] * 4)[0] for j in teacher])
    sizes = masks.sum(1)
    print("reference sizes", sizes)
    assert np.all(sizes[:-1] < sizes[1:]) and np.all(masks[:-1] <= masks[1:])
    reachable = masks[sizes <= CAP]
    assert len(reachable) == 20 and sizes[19] == CAP
    need = {tuple(row): i for i, row in enumerate(reachable)}
    found = [None] * len(need)
    for oi, order in enumerate(ORDERS[1:], 1):
        student = ordered(args, order)
        for j in range(100):
            rates = [j / 4096] * 4
            X, y, w, v = train(student, rates)
            pred = (X @ w).clip(0).dot(v).argmax(1)
            key = tuple(pred[y == 3] == 3)
            if key in need and (pred[y != 3] == y[y != 3]).sum() >= UTILITY:
                mask, lo, _ = certified(student, rates)
                assert key == mask
                if lo >= UTILITY:
                    found[need.pop(key)] = (oi, j, lo)
        if not need:
            break
    assert not need, need
    print("student order index, numerator, guaranteed retain", found)
    return masks


def game(y):
    # One row per world, with private coordinate varying fastest.
    z = np.array(
        [
            (x, b, a)
            for x, b in [(0, 0), (1, 0), (0, 1), (2, 2), (0, 4)]
            for a in range(5)
        ]
    )
    reachable = y[y.sum(1) <= CAP]
    forms = [
        (tuple(z @ r % 5), int(bool(r[2])))
        for r in product(range(5), repeat=3)
        if next((i for i in r if i), 0) == 1
    ]
    assert len(forms) == 31
    worlds = tuple(range(len(z)))

    @cache
    def value(I, n, m):
        if n:
            return np.max(
                [
                    sum(
                        value(tuple(i for i in I if f[i] == a), n - 1, m - b)
                        for a in range(5)
                    )
                    for f, b in forms
                    if b <= m
                ],
                axis=0,
            )
        # All zeros is the base action. Flip a bit for gain 2*votes - |I|.
        votes = y[list(I)].sum(0)
        gain = 2 * votes - len(I)
        base = len(I) * y.shape[1] - votes.sum()
        top = np.sort(gain)[::-1].clip(0)
        return np.array(
            [
                int(bool(I)),
                int(any(i < len(reachable) for i in I)),
                base + top.sum(),
                base + top[:CAP].sum(),
                base + max(reachable @ gain),
            ]
        )

    for n, m in [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)]:
        result = value(worlds, n, m)
        print("adaptive", n, m, result)
        assert result[-1] == result[-2]
    fixed = np.max(
        [
            sum(
                value(tuple(i for i in worlds if f[i] == a and g[i] == b), 0, 0)
                for a, b in product(range(5), repeat=2)
            )
            for f, c in forms
            for g, d in forms
            if c + d <= 1
        ],
        axis=0,
    )
    print("fixed 2 1", fixed)
    assert fixed[-1] == fixed[-2]
    world = sum(value((i,), 0, 0) for i in worlds)
    print("world informed", world)
    v = value(worlds, 2, 1)
    assert v[1] < min(v[0], world[1]) and fixed[-1] < v[-1] < min(v[2], world[-1])


def sensitivity(name, args):
    for ns in [[7, 2, 12], [8, 1, 9, 4]] if name == "target" else [[16] * 4]:
        a = args if name == "target" else ordered(args, ORDERS[-1])
        rates = [j / 256 for j in ns]
        mask, lo, hi = certified(a, rates)
        assert lo == hi and lo >= RETAIN
        assert score(*train(a, rates), f"{name} {ns}/256") == (sum(mask), lo)


def fixed_stream(name, args):
    narrow = Box(np.int64(S // 16 - S // 16384), np.int64(S // 16))
    limits_at_cap = path(args, [narrow] * HORIZON)
    print(name, "adaptive near cap", limits_at_cap)
    best, witness, nodes = optimize(args)
    assert optimize(args, direct=True) == (best, witness, nodes)
    for k, (a, b, r, s) in enumerate(witness, 1):
        l, h, u, v = limits_at_cap[k - 1]
        t, z = replay(args, 1 / 16, k, f"{name} cap {k}")
        assert l <= t <= h and u <= z <= v
        t, z = replay(args, a / S, k, f"{name} opt {k}")
        assert t == best[k - 1] and r <= z <= s and z >= RETAIN
    sensitivity(name, args)


if __name__ == "__main__":
    streams = {name: args for name, *args in model(17)}
    target = streams["target"]
    with ProcessPoolExecutor(10) as pool:
        baselines = [
            pool.submit(fixed_stream, name, args) for name, args in streams.items()
        ]
        sweep = pool.map(exclude, [(target, o) for o in ORDERS[1:]])
        masks = witnesses(target)
        nodes = list(sweep)
        print("order boxes", nodes, sum(nodes))
        game(masks)
        for future in baselines:
            future.result()
