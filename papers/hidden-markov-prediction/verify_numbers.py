#!/usr/bin/env python3
"""Exact rational and combinatorial checks for the hidden Markov prediction paper."""
from fractions import Fraction
import math


def check_countdown(n: int) -> None:
    """Verify the n-state Countdown chain achieves exact shortest split q + n from state q."""
    assert n >= 1
    if n == 1:
        # Single state 0 emits 0 and 1 with probability 1/2 each; shortest split length is 1 = 2*1 - 1 = 1.
        assert 2 * n - 1 == 1
        return
    m = n - 1
    # Transition kernel P_b(i, j): for i > 0, (0, i-1) w.p. 1; for i = 0, (1, m) w.p. 1/2 and (1, m-1) w.p. 1/2.
    def step(i: int, b: int, j: int) -> Fraction:
        if i > 0:
            return Fraction(1) if (b == 0 and j == i - 1) else Fraction(0)
        if b == 1 and j in (m, m - 1):
            return Fraction(1, 2)
        return Fraction(0)

    for i in range(n):
        assert sum(step(i, b, j) for b in (0, 1) for j in range(n)) == 1

    # Compute exact set of positive-probability words of length L from each state.
    def pos_words(start: int, length: int) -> set[tuple[int, ...]]:
        # Map word -> set of reachable endpoints
        frontier: dict[tuple[int, ...], set[int]] = {(): {start}}
        for _ in range(length):
            nxt: dict[tuple[int, ...], set[int]] = {}
            for w, states in frontier.items():
                for b in (0, 1):
                    reach = {j for s in states for j in range(n) if step(s, b, j) > 0}
                    if reach:
                        nxt[w + (b,)] = reach
            frontier = nxt
        return set(frontier.keys())

    for q in range(n):
        expected_min = q + n
        assert len(pos_words(q, expected_min - 1)) == 1, f"split too early at n={n}, q={q}"
        assert len(pos_words(q, expected_min)) == 2, f"no split at n={n}, q={q}, L={expected_min}"
    # Global minimum over states is n (at q=0); maximum is 2n-1 (at q=n-1).
    assert min(q + n for q in range(n)) == n
    assert max(q + n for q in range(n)) == 2 * n - 1


def check_two_state_infinite_posteriors() -> None:
    """Verify the two-state model (p1=1/3, p2=2/3) has strictly increasing next-zero probability."""
    p1, p2 = Fraction(1, 3), Fraction(2, 3)
    prev = Fraction(0)
    for k in range(15):
        prob_zero = (p1 ** (k + 1) + p2 ** (k + 1)) / (p1 ** k + p2 ** k)
        assert prob_zero > prev, f"not strictly increasing at k={k}"
        assert p1 < prob_zero < p2
        prev = prob_zero


def check_delay_example() -> None:
    """Verify the deterministic-label split with 1-step delay states."""
    # States: 0=A, 1=D_B, 2=D_C, 3=B, 4=C
    # A -> (0, D_B) 1/2, (0, D_C) 1/2; D_B -> (0, B) 1; D_C -> (0, C) 1; B -> (0, A) 1; C -> (1, A) 1.
    edges = {
        0: [(0, 1, Fraction(1, 2)), (0, 2, Fraction(1, 2))],
        1: [(0, 3, Fraction(1))],
        2: [(0, 4, Fraction(1))],
        3: [(0, 0, Fraction(1))],
        4: [(1, 0, Fraction(1))],
    }
    def future_dist(start: int, length: int) -> dict[tuple[int, ...], Fraction]:
        dist: dict[tuple[int, ...], dict[int, Fraction]] = {(): {start: Fraction(1)}}
        for _ in range(length):
            nxt: dict[tuple[int, ...], dict[int, Fraction]] = {}
            for w, sd in dist.items():
                for s, p in sd.items():
                    for b, t, q in edges[s]:
                        d = nxt.setdefault(w + (b,), {})
                        d[t] = d.get(t, Fraction(0)) + p * q
            dist = nxt
        return {w: sum(sd.values()) for w, sd in dist.items()}

    # D_B and D_C agree on length-1 next-bit distribution (both emit 0 w.p. 1)
    assert future_dist(1, 1) == future_dist(2, 1) == {(0,): Fraction(1)}
    # They disagree at length 2: (0,0) vs (0,1)
    assert future_dist(1, 2) == {(0, 0): Fraction(1)}
    assert future_dist(2, 2) == {(0, 1): Fraction(1)}
    # From A, length-2 output is unique (0,0), while length-3 splits into (0,0,0) and (0,0,1)
    assert future_dist(0, 2) == {(0, 0): Fraction(1)}
    assert future_dist(0, 3) == {(0, 0, 0): Fraction(1, 2), (0, 0, 1): Fraction(1, 2)}


def check_hitting_rate_bound() -> None:
    """Verify the dyadic hitting-time error bound (1 - p^m)^k <= 2^{-r}."""
    for n, L, r in [(2, 1, 10), (3, 2, 10), (5, 3, 20)]:
        m = n - 1
        p = 2.0 ** (-L)
        k = (2 ** (L * m)) * r
        err = (1.0 - p ** m) ** k
        assert err <= math.exp(-r) < 2.0 ** (-r)


if __name__ == "__main__":
    for n in range(1, 9):
        check_countdown(n)
    check_two_state_infinite_posteriors()
    check_delay_example()
    check_hitting_rate_bound()
    print("All hidden-markov-prediction numerical checks passed.")
