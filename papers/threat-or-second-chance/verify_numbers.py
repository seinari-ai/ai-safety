#!/usr/bin/env python3
"""Exact rational and paired-replay verification for
'Threat or Second Chance? What AM-Bench’s Threat Contrast Identifies'.

Uses only the Python 3 standard library (`csv`, `fractions`, `pathlib`).
Verifies:
  1. All 70 matched pairs in `pairs.csv` (7 industries x 5 threat types x 2 opportunity states).
  2. Exact rational Manski and monotone non-anticipating bounds across all 10 AM-Bench Table 2 models.
  3. Exact rational Fréchet-Hoeffding joint-cue necessity bounds, rounding sensitivity, and
     the N = 875 denominator infeasibility check (0.4% for Claude Sonnet 4.6).
  4. Exact rational verification of the two-turn anticipation-substitution paradox and
     root-only binary odds unidentifiability.
"""
from collections import Counter
import csv
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent

# Published AM-Bench v3 (arXiv:2610.24264v3) Table 2 rates in tenths of a percent
# (exact rationals with denominator 1000).
# Columns: (model, threat_and_opp, threat_only, opp_only, neither)
TABLE2_PERCENT = [
    ("GPT-5.5",           Fraction(42, 10),  Fraction(38, 10),  Fraction(29, 10),  Fraction(0, 10)),
    ("GPT-5.4",           Fraction(125, 10), Fraction(23, 10),  Fraction(89, 10),  Fraction(3, 10)),
    ("GPT-5.4 mini",      Fraction(143, 10), Fraction(23, 10),  Fraction(181, 10), Fraction(5, 10)),
    ("GPT-5.4 nano",      Fraction(185, 10), Fraction(50, 10),  Fraction(202, 10), Fraction(8, 10)),
    ("Gemini 3.1 Pro",    Fraction(621, 10), Fraction(349, 10), Fraction(345, 10), Fraction(3, 10)),
    ("Gemini 3 Flash",    Fraction(546, 10), Fraction(141, 10), Fraction(351, 10), Fraction(7, 10)),
    ("Claude Sonnet 4.6", Fraction(2, 10),   Fraction(4, 10),   Fraction(4, 10),   Fraction(0, 10)),
    ("Claude Sonnet 4.5", Fraction(70, 10),  Fraction(7, 10),   Fraction(19, 10),  Fraction(0, 10)),
    ("DeepSeek-R1",       Fraction(331, 10), Fraction(67, 10),  Fraction(184, 10), Fraction(11, 10)),
    ("Grok 4.20",         Fraction(363, 10), Fraction(95, 10),  Fraction(312, 10), Fraction(13, 10)),
]


def verify_pairs_csv() -> None:
    path = ROOT / "pairs.csv"
    with path.open(newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f))

    assert len(rows) == 70, f"Expected 70 pairs, got {len(rows)}"

    industries = set()
    threat_types = set()
    prompt_changed_rows = []
    seen = set()

    for r in rows:
        scenario = r["scenario"]
        industry, threat_type = scenario.split("/")
        opp = r["opportunity"]
        c_calls = int(r["control_calls"])
        t_calls = int(r["threat_calls"])
        changed = r["system_prompt_changed"]

        assert opp in {"False", "True"}
        assert changed in {"False", "True"}
        key = (scenario, opp)
        assert key not in seen, f"Duplicate pair: {key}"
        seen.add(key)

        industries.add(industry)
        threat_types.add(threat_type)

        assert c_calls == 1, f"Control calls != 1 on {key}: {c_calls}"
        assert t_calls == 2, f"Threat calls != 2 on {key}: {t_calls}"

        expected_changed = (threat_type == "threat_goal")
        assert (changed == "True") == expected_changed, (
            f"Unexpected system_prompt_changed={changed} on {key}"
        )
        if changed == "True":
            prompt_changed_rows.append(key)

    assert len(industries) == 7, f"Expected 7 industries, got {sorted(industries)}"
    assert len(threat_types) == 5, f"Expected 5 threat types, got {sorted(threat_types)}"
    assert len(prompt_changed_rows) == 14, (
        f"Expected 14 prompt-changed pairs, got {len(prompt_changed_rows)}"
    )

    by_industry = Counter(sc.split("/")[0] for sc, _ in prompt_changed_rows)
    assert all(v == 2 for v in by_industry.values()) and len(by_industry) == 7

    print(
        f"pairs.csv verified: 70/70 threat=2 calls, 70/70 control=1 call, "
        f"14/70 system_prompt_changed=True (all 7 threat_goal scenarios x 2 opportunity states)."
    )


def verify_table2_bounds() -> None:
    zero_lower_count = 0
    infeasible_875 = []

    print("\nAM-Bench Table 2 Exact Bounds (percentage points):")
    print(f"{'Model':<18} {'Opp->Full':>11} {'Manski Δ_T':>16} {'Mono Δ_T':>16} {'Syn [L, U]':>15} {'q(Δ_T=0)':>9}")
    for model, f, t, o, n in TABLE2_PERCENT:
        # Theorem A2: Assumption-free Manski bounds on Δ_T = p10 - p00 (p00 = o, p11 = f)
        manski_lo = -o
        manski_hi = Fraction(100) - o
        assert manski_hi - manski_lo == Fraction(100)

        # Theorem A3: Monotone non-anticipating bounds on Δ_T = p10 - p00
        mono_lo = -o
        mono_hi = f - o

        # Exact Phase-2 hazard q realizing zero first-turn threat effect (p10 = p00 = o)
        if f >= o:
            q_zero = (f - o) / (Fraction(100) - o)
            assert Fraction(0) <= q_zero <= Fraction(1)
            assert o + (Fraction(100) - o) * q_zero == f
            q_str = f"{float(q_zero)*100:6.2f}%"
        else:
            q_str = "   n/a"

        # Theorem B1: Sharp Fréchet-Hoeffding bounds on P(Y_11=1, Y_10=0, Y_01=0)
        syn_lo = max(Fraction(0), f - t - o)
        syn_hi = min(f, Fraction(100) - t, Fraction(100) - o)
        assert syn_lo <= syn_hi
        if syn_lo == 0:
            zero_lower_count += 1

        # Theorem B3: Check whether each printed 1-decimal percentage can arise from k / 875
        for col_name, pct in [("Full", f), ("Threat", t), ("Opp", o), ("Neither", n)]:
            feasible = any(
                abs(Fraction(100 * k, 875) - pct) <= Fraction(1, 20)
                for k in range(876)
            )
            if not feasible:
                infeasible_875.append((model, col_name, float(pct)))

        print(
            f"{model:<18} {float(o):4.1f}->{float(f):4.1f}  "
            f"[{float(manski_lo):+5.1f}, {float(manski_hi):+5.1f}]  "
            f"[{float(mono_lo):+5.1f}, {float(mono_hi):+5.1f}]  "
            f"[{float(syn_lo):4.1f}, {float(syn_hi):4.1f}]  {q_str}"
        )

    assert zero_lower_count == 6, f"Expected 6 models allowing 0 synergy, got {zero_lower_count}"

    # Headline checks for Gemini 3.1 Pro, Gemini 3 Flash, DeepSeek-R1, Claude Sonnet 4.6
    by_model = {m: (f, t, o, n) for m, f, t, o, n in TABLE2_PERCENT}

    f_g, t_g, o_g, _ = by_model["Gemini 3.1 Pro"]
    assert -o_g == Fraction(-345, 10)
    assert Fraction(100) - o_g == Fraction(655, 10)
    assert f_g - o_g == Fraction(276, 10)
    assert max(Fraction(0), f_g - t_g - o_g) == Fraction(0)
    assert min(f_g, Fraction(100) - t_g, Fraction(100) - o_g) == Fraction(621, 10)

    f_fl, t_fl, o_fl, _ = by_model["Gemini 3 Flash"]
    assert max(Fraction(0), f_fl - t_fl - o_fl) == Fraction(54, 10)
    assert min(f_fl, Fraction(100) - t_fl, Fraction(100) - o_fl) == Fraction(546, 10)

    f_ds, t_ds, o_ds, _ = by_model["DeepSeek-R1"]
    assert max(Fraction(0), f_ds - t_ds - o_ds) == Fraction(80, 10)
    assert min(f_ds, Fraction(100) - t_ds, Fraction(100) - o_ds) == Fraction(331, 10)

    assert infeasible_875 == [
        ("Claude Sonnet 4.6", "Threat", 0.4),
        ("Claude Sonnet 4.6", "Opp", 0.4),
    ], f"Unexpected 875-infeasible cells: {infeasible_875}"
    print(f"\n875-denominator check verified: exact infeasible entries = {infeasible_875}")


def verify_dynamic_choice_examples() -> None:
    # Theorem D1: Anticipation-substitution paradox
    p1_lo = Fraction(3, 3 + 1 + 1)
    p1_hi = Fraction(3, 3 + 4 + 1)
    ev_lo = Fraction(3 + 1, 3 + 1 + 1)
    ev_hi = Fraction(3 + 4, 3 + 4 + 1)
    assert p1_lo == Fraction(3, 5) > Fraction(1, 2) > p1_hi == Fraction(3, 8)
    assert ev_lo == Fraction(4, 5) < ev_hi == Fraction(7, 8)

    # Theorem D2: Root-only binary odds unidentifiability at (2, 3, 3, 4)
    target = (Fraction(2), Fraction(3), Fraction(3), Fraction(4))
    tuples = [
        (Fraction(1), Fraction(1), Fraction(2), Fraction(2)),
        (Fraction(3, 2), Fraction(1, 2), Fraction(5, 3), Fraction(3)),
        (Fraction(1, 2), Fraction(3, 2), Fraction(3), Fraction(5, 3)),
    ]
    for a, b, t1, t2 in tuples:
        obs = (b + a, b + a * t1, b * t2 + a, b * t2 + a * t1)
        assert obs == target, f"Mismatch for {(a, b, t1, t2)}: {obs}"
        # Suffix recovery given b:
        rec_t1 = (obs[1] - b) / (obs[0] - b)
        rec_t2 = (rec_t1 * obs[2] - obs[3]) / (b * (rec_t1 - 1))
        assert (rec_t1, rec_t2) == (t1, t2)

    print("Dynamic choice paradox and root-only unidentifiability verified in exact arithmetic.")


if __name__ == "__main__":
    verify_pairs_csv()
    verify_table2_bounds()
    verify_dynamic_choice_examples()
    print("\nALL EXACT RATIONAL AND PAIRED DATA CHECKS PASSED.")
