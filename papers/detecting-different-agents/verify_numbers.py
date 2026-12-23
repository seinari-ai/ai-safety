#!/usr/bin/env python3
"""Exact rational and numerical checks for the detecting-different-agents paper."""
from fractions import Fraction
import math


def check_centered_spectral_pair(n: int, m: int, R: int) -> None:
    """Verify the exact finite-difference spectral construction for (n, m, R)."""
    L = n + m - 1
    w = [((-1) ** j) * math.comb(L, j) for j in range(L + 1)]
    Z = sum(w[:n])
    assert Z == ((-1) ** (n - 1)) * math.comb(L - 1, n - 1)
    assert Z != 0
    cA = [Fraction(w[i], Z) for i in range(n)]
    cB = [Fraction(-w[n + j], Z) for j in range(m)]
    assert sum(cA) == 1 and sum(cB) == 1

    # Moments agree for k < L and differ by (-1)^L L! / Z at k = L
    for k in range(L):
        mA = sum(cA[i] * (i ** k) for i in range(n))
        mB = sum(cB[j] * ((n + j) ** k) for j in range(m))
        assert mA == mB
    mA_L = sum(cA[i] * (i ** L) for i in range(n))
    mB_L = sum(cB[j] * ((n + j) ** L) for j in range(m))
    assert mA_L - mB_L == Fraction(((-1) ** L) * math.factorial(L), Z)

    # Rank-one shear D = (I + 1(c - u)^T) diag(poles) (I - 1(c - u)^T)
    def build_D(c: list[Fraction], poles: list[int]) -> list[list[Fraction]]:
        d = len(c)
        u = Fraction(1, d)
        b = [ci - u for ci in c]
        # (I + 1 b^T) diag(p) (I - 1 b^T)
        # First M = diag(p) (I - 1 b^T): M[i,j] = p[i] * (delta_{ij} - b[j])
        M = [[poles[i] * ((1 if i == j else 0) - b[j]) for j in range(d)] for i in range(d)]
        # D[i,j] = M[i,j] + sum_k b[k] * M[k,j]
        col_bM = [sum(b[k] * M[k][j] for k in range(d)) for j in range(d)]
        return [[M[i][j] + col_bM[j] for j in range(d)] for i in range(d)]

    DA = build_D(cA, list(range(n)))
    DB = build_D(cB, list(range(n, n + m)))
    sizeA = sum(abs(x) for row in DA for x in row)
    sizeB = sum(abs(x) for row in DB for x in row)
    s = Fraction(1, 1 + R * n * sizeA + R * m * sizeB)
    for d_sz, D in [(n, DA), (m, DB)]:
        for row in D:
            for val in row:
                assert d_sz * abs(s * val) <= Fraction(1, R)


def check_three_state_bounds() -> None:
    """Verify the 3.3e53 (centered), 1.24e52 (tightened poles), and 5.5e51 (initial poles) bounds."""
    eps = 0.05
    kappa = (1.0 - 2.0 * eps) * math.log((1.0 - eps) / eps)
    assert abs(kappa - 0.9 * math.log(19.0)) < 1e-15
    assert kappa > 2.646  # 0.9 * 2.944438979... = 2.649995...

    # 1. Centered 3-state construction: R = 10^27, h = 2/R
    R = 10**27
    h_centered = 2.0 / R
    info_upper_centered = 2.0 * (h_centered ** 2) / (1.0 - h_centered)
    lb_centered = kappa / info_upper_centered
    assert lb_centered > 3.3e53, f"got {lb_centered:.3e}"

    # 2. Original positive-pole construction: A={1/2, t, 2t}, B={1/2+t^6, 3t, 4t}, t = 1/21600
    t = Fraction(1, 21600)
    p = Fraction(1, 2)
    q = p + t**6
    poles = [p, t, 2 * t, q, 3 * t, 4 * t]
    A_set = {p, t, 2 * t}
    w = {}
    for s_val in poles:
        prod = Fraction(1)
        for u_val in poles:
            if u_val != s_val:
                prod *= (s_val - u_val)
        w[s_val] = Fraction(1) / prod
    S_val = sum(w[s_val] for s_val in A_set)
    tau = float(Fraction(16) / abs(S_val))  # 2^(5-1) / |S|
    assert tau < 9.84e-27 and tau > 9.83e-27, f"tau={tau:.6e}"

    # Forward strength h = 155 / 10^28 -> > 5.5e51
    h_init = 155e-28
    lb_init = kappa / (2.0 * h_init**2 / (1.0 - h_init))
    assert lb_init > 5.5e51, f"got {lb_init:.3e}"

    # Tightened forward strength h = 103 / 10^28 -> > 1.24e52
    h_tight = 103e-28
    lb_tight = kappa / (2.0 * h_tight**2 / (1.0 - h_tight))
    assert lb_tight > 1.24e52, f"got {lb_tight:.3e}"

    # Asymptotic constant kappa(0.05) / (2 * tau^2)
    asymp = kappa / (2.0 * tau**2)
    assert asymp > 1.36e52


def check_state_marker_returns() -> None:
    """Verify the state-emitting marker family positive-lag return matching."""
    for d, e in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]:
        D = d + e
        sgn = (-1) ** d
        w = [((-1) ** j) * math.comb(D, j) for j in range(D + 1)]
        cA = [sgn * w[j] for j in range(1, d + 1)]
        cB = [-sgn * w[j] for j in range(d + 1, D + 1)]
        assert sum(cA) == math.comb(D - 1, d) - sgn
        assert sum(cB) == math.comb(D - 1, d)
        for k in range(1, D):
            mA = sum(cA[i] * ((i + 1) ** k) for i in range(d))
            mB = sum(cB[j] * ((d + 1 + j) ** k) for j in range(e))
            assert mA == mB
        mA_D = sum(cA[i] * ((i + 1) ** D) for i in range(d))
        mB_D = sum(cB[j] * ((d + 1 + j) ** D) for j in range(e))
        assert abs(mA_D - mB_D) == math.factorial(D)


if __name__ == "__main__":
    for (n, m) in [(1, 1), (1, 3), (2, 2), (2, 3), (3, 3), (3, 4)]:
        check_centered_spectral_pair(n, m, 100)
    check_three_state_bounds()
    check_state_marker_returns()
    print("All detecting-different-agents numerical checks passed.")
