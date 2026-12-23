import Oversight.KL
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Finite real Rényi orders strictly above one. -/
noncomputable section
namespace Oversight
open Filter Real

/-- Both ordered Rényi divergences are at most ε nats. Subtract one from the
moment and its budget to normalize the ratio score at one. -/
def renyiLaw (q ε : ℝ) : Law :=
  pairLaw (fun x => x ^ (q - 1) - 1) (exp ((q - 1) * ε) - 1)

/-- Recover the usual binary power moment. `pairLaw` enforces common support,
so a zero denominator here occurs with zero numerator and contributes zero. -/
theorem renyi_row_iff {q ε a b : ℝ} (hq : 1 < q)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    rowCost (fun x => x ^ (q - 1) - 1) a b ≤ exp ((q - 1) * ε) - 1 ↔
    a ^ q / b ^ (q - 1) + (1 - a) ^ q / (1 - b) ^ (q - 1) ≤ exp ((q - 1) * ε) := by
  have term (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x * (x / y) ^ (q - 1) = x ^ q / y ^ (q - 1) := by
    rw [div_rpow hx hy, ← mul_div_assoc, ← rpow_one_add' hx (by linarith),
      show 1 + (q - 1) = q by ring]
  unfold rowCost
  rw [mul_sub, mul_sub, term a b ha.1 hb.1,
    term (1 - a) (1 - b) (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
  constructor <;> intro h <;> linarith

private theorem power_score {q : ℝ} (hq : 1 < q) :
    RatioScore (fun x => x ^ (q - 1) - 1) where
  mono := fun hx h => sub_le_sub_right (rpow_le_rpow hx.le h (sub_nonneg.mpr hq.le)) 1
  unit := by simp
  cont := (continuous_rpow_const (sub_nonneg.mpr hq.le)).continuousAt.sub continuousAt_const
  floor := by
    intro x hx hx'
    linarith [mul_nonneg hx.le (rpow_nonneg hx.le (q - 1))]

theorem renyi_blind {q ε : ℝ} (hq : 1 < q) (hε : 0 ≤ ε) : Blind (renyiLaw q ε) :=
  (power_score hq).blind (sub_nonneg.mpr (one_le_exp (mul_nonneg (sub_nonneg.mpr hq.le) hε)))

theorem renyi_scale {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    HasScale (renyiLaw q ε) (fun T => (1 / (T : ℝ)) ^ (1 - 1 / q)) := by
  apply (power_score hq).scale (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hq) hε)))
  have hqp := zero_lt_one.trans hq
  let γ := 1 - 1 / q
  have hg : 0 < γ := sub_pos.mpr ((div_lt_one hqp).mpr hq)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    ((tendsto_rpow_neg_atTop hg).comp tendsto_natCast_atTop_atTop).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2)] with T ht hr
  change 1 ≤ (T : ℝ) at ht
  change (T : ℝ) ^ (-γ) ≤ 1 / 2 at hr
  have ht' := zero_lt_one.trans_le ht
  have hp := rpow_pos_of_pos ht' (-γ)
  have hx : T * (T : ℝ) ^ (-γ) = (T : ℝ) ^ (1 / q) := by
    rw [← rpow_one_add' ht'.le (by unfold γ; linarith [one_div_pos.mpr hqp]),
      show 1 + -γ = 1 / q by unfold γ; ring]
  have hm : (T : ℝ) ^ (-γ) * ((T : ℝ) ^ (1 / q)) ^ (q - 1) = 1 := by
    rw [← rpow_mul ht'.le, ← rpow_add ht',
      show -γ + 1 / q * (q - 1) = 0 by unfold γ; field_simp; ring, rpow_zero]
  rw [one_div (T : ℝ), inv_rpow ht'.le, ← rpow_neg ht'.le, hx]
  refine ⟨⟨hp, by linarith⟩, one_le_rpow ht (one_div_pos.mpr hqp).le, ?_⟩
  rw [mul_sub, hm, mul_one]
  constructor <;> linarith

end Oversight
