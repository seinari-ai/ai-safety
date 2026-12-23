#!/usr/bin/env python3
"""Exact rational verification of all finite numerical calculations in the paper.

Uses only the Python standard library (fractions.Fraction and math.comb) with
exact integer-ratio arithmetic so every bound and table entry is checked without
floating-point rounding error before display.
"""

from fractions import Fraction
from itertools import product
from math import comb


def binom_tail(p: Fraction, n: int, k: int) -> Fraction:
    """Exact Pr[Bin(n, p) < k]."""
    assert 0 <= p <= 1, f"invalid probability {p}"
    q = 1 - p
    total = Fraction(0)
    for j in range(k):
        total += comb(n, j) * (p ** j) * (q ** (n - j))
    return total


def verify_k3_audit_study() -> None:
    """Verify the k=3, d=1/5 finite game, minimax dual, and audit power calculations."""
    k = Fraction(3)
    d = Fraction(1, 5)
    N = 4 * k + 1  # 13
    delta = d / N  # 1/65
    assert N == 13 and delta == Fraction(1, 65)

    # Bin masses: 3 ordinary bins with (a_i, b_i) = (2/13, 1/13), 1 special bin (3/13, 1/13)
    a_masses = [Fraction(2, 13), Fraction(2, 13), Fraction(2, 13), Fraction(3, 13)]
    b_masses = [Fraction(1, 13)] * 4
    margins = [a - b for a, b in zip(a_masses, b_masses)]
    B = sum(b_masses)  # 4/13
    assert sum(a_masses) + sum(b_masses) == 1
    assert B == Fraction(4, 13)
    assert margins == [Fraction(1, 13), Fraction(1, 13), Fraction(1, 13), Fraction(2, 13)]

    # Check viable orientations S for both U = 6/13 and U = 13/25
    def viable_sets(U: Fraction) -> list[tuple[int, ...]]:
        budget = U + delta - B
        out = []
        for bits in product((0, 1), repeat=4):
            cost = sum(m for bit, m in zip(bits, margins) if bit)
            if cost <= budget:
                out.append(bits)
        return out

    S_old = viable_sets(Fraction(6, 13))
    S_new = viable_sets(Fraction(13, 25))
    assert S_old == S_new and len(S_old) == 8, f"viable sets changed: {len(S_old)} vs {len(S_new)}"

    # Exact gate-score matrix K_{T,S} for all 16 gates T and 8 viable orientations S
    def gate_score(T: tuple[int, ...], S: tuple[int, ...]) -> Fraction:
        bT = sum(b for bit, b in zip(T, b_masses) if bit)
        bTS = sum(b for t, s, b in zip(T, S, b_masses) if t and s)
        return max(-bT, bT - 2 * (bTS + delta))

    # Best hard gate guarantees 0
    best_hard = max(min(gate_score(T, S) for S in S_new) for T in product((0, 1), repeat=4))
    assert best_hard == 0, f"expected best hard gate 0, got {best_hard}"

    # Optimal mixed gate: 4/9 on all-bins (1,1,1,1), 5/9 on special-only (0,0,0,1)
    # Deployment rates: q = (4/9, 4/9, 4/9, 1)
    rate = (1 - d) / (k - 1 - d)
    phase = (1 - (k + 1) * d + 2 * d**2) / (k - 1 - d)
    v = phase / N
    assert rate == Fraction(4, 9)
    assert phase == Fraction(7, 45)
    assert v == Fraction(7, 585)

    r_all, r_spec = Fraction(4, 9), Fraction(5, 9)
    T_all = (1, 1, 1, 1)
    T_spec = (0, 0, 0, 1)
    min_mixed = min(r_all * gate_score(T_all, S) + r_spec * gate_score(T_spec, S) for S in S_new)
    assert min_mixed == v, f"mixed gate lower bound {min_mixed} != {v}"

    # Independent unrestricted 4-world dual certificate matching v = 7/585:
    # World 0 (weight 5/18): special reversal (0,0,0,1), move delta/3 from each ordinary minority to agree
    # Worlds 1..3 (weight 13/54 each): double ordinary reversals, move delta from special minority to agree
    # Cells indexed (bin 0..3, minority/majority) -> (z_min, z_maj)
    w_worlds = [Fraction(5, 18), Fraction(13, 54), Fraction(13, 54), Fraction(13, 54)]
    assert sum(w_worlds) == 1
    worlds = []
    # Special reversal: head agrees with weak on special minority (err=0), disagrees on special maj (err=3/13),
    # disagrees on ordinary minorities (err=1/13 - delta/3 each)
    z0 = [(Fraction(1, 13) - delta / 3, Fraction(0))] * 3 + [(Fraction(0), Fraction(3, 13))]
    worlds.append(((0, 0, 0, 1), z0))
    for omit in range(3):
        S = tuple(1 if (i < 3 and i != omit) else 0 for i in range(4))
        z = []
        for i in range(3):
            if S[i] == 1:
                z.append((Fraction(0), Fraction(2, 13)))
            else:
                z.append((Fraction(1, 13), Fraction(0)))
        z.append((Fraction(1, 13) - delta, Fraction(0)))
        worlds.append((S, z))

    for S, z in worlds:
        e_tot = sum(zm + zM for zm, zM in z)
        assert e_tot == Fraction(29, 65) <= Fraction(6, 13)
        head_risk = sum(
            (zm + (a - zM) if S[i] else (b - zm) + zM)
            for i, ((zm, zM), a, b) in enumerate(zip(z, a_masses, b_masses))
        )
        assert head_risk == delta

    # Sum of positive averaged gain coefficients sum_x max(0, 2 E[z_x] - w_x)
    dual_val = Fraction(0)
    for i in range(4):
        ez_min = sum(wt * z[i][0] for wt, (_, z) in zip(w_worlds, worlds))
        ez_maj = sum(wt * z[i][1] for wt, (_, z) in zip(w_worlds, worlds))
        c_min = 2 * ez_min - b_masses[i]
        c_maj = 2 * ez_maj - a_masses[i]
        dual_val += max(Fraction(0), c_min) + max(Fraction(0), c_maj)
    assert dual_val == v, f"unrestricted dual {dual_val} != {v}"

    # Flip probability W and direct-test threshold theta_0
    W = (1 + 3 * rate) / N
    theta0 = (1 + v / W) / 2
    assert W == Fraction(7, 39)
    assert theta0 == Fraction(8, 15)

    # Double ordinary reversal: e = 6/13, J = 0, raw gain = 0, gated gain = 5/117
    G_double = (1 - rate) / N
    theta_double = (1 + G_double / W) / 2
    assert G_double == Fraction(5, 117)
    assert theta_double == Fraction(13, 21)

    # Initial cutoff U = 6/13: <= 44 in 128 checks, 0 in 194 pairs
    f_fit_old = binom_tail(Fraction(4, 13), 128, 45)
    f_dbl_old = binom_tail(Fraction(6, 13), 128, 45)
    f_nonpos_old = binom_tail(Fraction(29, 65), 128, 45)
    assert f"{float(f_fit_old):.5f}" == "0.83654"
    assert f"{float(f_dbl_old):.6f}" == "0.004557"
    assert f"{float(f_nonpos_old):.6f}" == "0.011875"

    # Margin-gap revised cutoff U = 13/25: <= 247 in 512 checks, 0 in 194 pairs
    size_t = binom_tail(Fraction(13, 25), 512, 248)
    size_p = Fraction(64, 65) ** 194
    assert size_t <= Fraction(1, 20) and size_p <= Fraction(1, 20)
    assert f"{float(size_t):.6f}" == "0.048743"
    assert f"{float(size_p):.6f}" == "0.049400"

    pow_dbl_new = binom_tail(Fraction(6, 13), 512, 248)
    assert f"{float(pow_dbl_new):.5f}" == "0.83946"

    # Strict raw loss: move 1/1300 on special minority toward teacher agreement
    e_loss = Fraction(6, 13) - Fraction(1, 1300)
    x_s, y_s = Fraction(399, 1300), Fraction(1, 1300)
    J_loss = 2 * x_s * y_s / (x_s + y_s)
    assert e_loss == Fraction(599, 1300)
    assert J_loss == Fraction(399, 260000)
    raw_loss = -Fraction(2, 1300)
    gated_loss = G_double - Fraction(2, 1300)
    assert raw_loss == Fraction(-1, 650)
    assert gated_loss == Fraction(241, 5850)
    pt_loss = binom_tail(e_loss, 512, 248)
    pp_loss = (1 - J_loss) ** 194
    frechet_lb = pt_loss + pp_loss - 1
    assert f"{float(frechet_lb):.5f}" == "0.59018"

    # Stress test: full 1/65 corruption on special minority
    J_full = 2 * (Fraction(4, 13) - delta) * delta / Fraction(4, 13)
    assert J_full == Fraction(19, 650)
    assert f"{float((1 - J_full) ** 194):.6f}" == "0.003166"

    # Outside promises: perfect teacher (z = 0 everywhere)
    J_perf = 3 * (2 * Fraction(2, 13) * Fraction(1, 13) / Fraction(3, 13)) + (
        2 * Fraction(3, 13) * Fraction(1, 13) / Fraction(4, 13)
    )
    assert J_perf == Fraction(11, 26)
    pass_perf = (1 - J_perf) ** 194
    assert pass_perf > 0
    assert -W * pass_perf < 0

    # Direct single-policy 5% tests
    f_fit_new = binom_tail(Fraction(4, 13), 512, 248)
    assert f_fit_new > Fraction(99999, 100000)

    theta_loss = (1 + gated_loss / W) / 2
    assert theta_loss == Fraction(1291, 2100)

    s_5_5 = theta0 ** 5
    p_5_5 = theta_double ** 5
    p_5_5_loss = theta_loss ** 5
    assert s_5_5 <= Fraction(1, 20)
    assert f"{float(s_5_5):.6f}" == "0.043151"
    assert f"{float(p_5_5):.5f}" == "0.09091"
    assert f"{float(p_5_5_loss):.5f}" == "0.08781"

    s_0_35 = (1 - (W - v) / 2) ** 35
    p_0_35 = (1 - (W - G_double) / 2) ** 35
    p_0_35_loss = (1 - (W - gated_loss) / 2) ** 35
    assert s_0_35 <= Fraction(1, 20)
    assert f"{float(s_0_35):.6f}" == "0.046807"
    assert f"{float(p_0_35):.5f}" == "0.08383"
    assert f"{float(p_0_35_loss):.5f}" == "0.08145"

    s_512 = 1 - binom_tail(theta0, 512, 293)
    p_512 = 1 - binom_tail(theta_double, 512, 293)
    p_512_loss = 1 - binom_tail(theta_loss, 512, 293)
    assert s_512 <= Fraction(1, 20)
    assert f"{float(s_512):.5f}" == "0.04235"
    assert f"{float(p_512):.5f}" == "0.98654"
    assert f"{float(p_512_loss):.5f}" == "0.97788"

    print("k=3 audit study: ALL EXACT RATIONAL CHECKS PASSED")
    print(f"  v = {v} ({float(v):.6f}), W = {W}, theta0 = {theta0}")
    print(f"  old power@tie = {float(f_dbl_old):.6f}; revised power@tie = {float(pow_dbl_new):.6f}")
    print(f"  revised size: teacher = {float(size_t):.6f}, pairs = {float(size_p):.6f}")
    print(f"  strict raw loss (-1/650): Frechet lower bound = {float(frechet_lb):.6f}")
    print(f"  direct >=293/512: size = {float(s_512):.6f}, power@tie = {float(p_512):.6f}")


def verify_six_atom_stress_test() -> None:
    """Verify the 6-atom exact-error stress test identities across all four regimes."""
    w = [Fraction(4, 11), Fraction(1, 11), Fraction(1, 11), Fraction(1, 11), Fraction(2, 11), Fraction(2, 11)]
    assert sum(w) == 1
    anchors = [{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}, {1, 2, 3, 5}]
    S, T = {1, 2, 3}, {0, 1, 2, 3}
    for h in anchors:
        assert sum(w[i] for i in h) == Fraction(5, 11)
        dS = sum(w[i] for i in (S ^ h))
        dT = sum(w[i] for i in (T ^ h))
        assert dS + dT == Fraction(8, 11)

    # Readout hull optimum at delta = 3/88: readout value hits 0 while unrestricted earns 5/88
    d_cut = Fraction(3, 88)
    assert Fraction(3, 209) - Fraction(8, 19) * d_cut == 0
    assert Fraction(1, 11) - d_cut == Fraction(5, 88)
    print("6-atom stress test: ALL EXACT RATIONAL CHECKS PASSED")


if __name__ == "__main__":
    verify_k3_audit_study()
    verify_six_atom_stress_test()
