import Pure.UniversalPrior.Bernoulli
import Pure.UniversalPrior.SchnorrRound

/-! A computable biased coin, an observed bit, and an integer spacing
certificate. A paired block has the same mass in both orientations. -/
namespace UniversalPrior.Weighted
open MeasureTheory ProbabilityTheory Weak Filter

structure Bias where
  p : ℝ
  comp : Lower (Bernoulli.chance p)
  lo : 0 < p
  hi : p < 1
  x : Bool
  base : ℕ
  base_pos : 0 < base
  small : ∀ b, 1/(2:ℝ)^base ≤ Bernoulli.chance p b
  large : ∀ b, (Bernoulli.chance p b)^base ≤ 1/2

noncomputable def bit (w : Bias) : Measure Bool := bernoulliMeasure true false ⟨w.p,w.lo.le,w.hi.le⟩
instance (w : Bias) : IsProbabilityMeasure (bit w) := by unfold bit; infer_instance
noncomputable def coin (w : Bias) : Measure Path := Measure.infinitePi (fun _ : ℕ => bit w)
instance (w : Bias) : IsProbabilityMeasure (coin w) := by unfold coin; infer_instance
noncomputable def mass (w : Bias) (S : Set Path) := (coin w).real S

def pattern (w : Bias) (i : ℕ) := List.replicate (i+3) w.x ++ List.replicate (i+3) (!w.x)
def early (w : Bias) (i : ℕ) (y : Word) := y ++ pattern w i
noncomputable def ρ (w : Bias) (i : ℕ) := (w.p * (1-w.p))^(i+3)

def block (w : Bias) (i n : ℕ) : Set Path := {α | α ∈ Weak.cyl (early w i (pref α n))}

theorem ρ_pos (w : Bias) (i : ℕ) : 0 < ρ w i := pow_pos (mul_pos w.lo (sub_pos.mpr w.hi)) _
theorem ρ_le (w : Bias) (i : ℕ) : ρ w i ≤ Weak.ρ i := by
  have he : Weak.ρ i = (1/4:ℝ)^(i+3) := by
    rw [Weak.ρ,show span i = 2*(i+3) by unfold span; omega,pow_mul,div_pow,one_pow]; norm_num
  rw [he]; exact pow_le_pow_left₀ (mul_pos w.lo (sub_pos.mpr w.hi)).le (by nlinarith [sq_nonneg (w.p-1/2)]) _

theorem early_length (w : Bias) (i : ℕ) (y : Word) : (early w i y).length = y.length + span i := by
  simp [early,pattern,span]; omega
end UniversalPrior.Weighted
