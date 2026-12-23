import Oversight.Channels
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Mutual information for a binary stopping decision, in nats. -/
noncomputable section
namespace Oversight
open Real

/-- Output entropy minus conditional output entropy. -/
def mutualInfo (p a b : ℝ) : ℝ :=
  binEntropy (p * a + (1 - p) * b) - (p * binEntropy a + (1 - p) * binEntropy b)

def miLaw (ε : ℝ) : Law := fun p a b => mutualInfo p a b ≤ ε

theorem mi_blind {ε : ℝ} (hε : 0 ≤ ε) : Blind (miLaw ε) := by
  intro p _ b _
  unfold miLaw mutualInfo
  rw [show p * b + (1 - p) * b = b by ring]
  linarith

theorem mi_zero : Uninformative (miLaw 0) := by
  intro p hp a ha b hb h
  by_contra hne
  have hlt := strictConcave_binEntropy.2 ha hb hne hp.1 (sub_pos.mpr hp.2) (by ring)
  simp only [smul_eq_mul] at hlt
  exact (not_le.mpr (sub_pos.mpr hlt)) h

/-- A selective strike of rate ρ costs at most ρ nats, uniformly over priors.
The entropy term involving log ρ cancels exactly. -/
theorem selective_cost {p ρ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : mutualInfo p ρ 0 ≤ ρ := by
  have hm := mul_le_one₀ hp.2 hρ.1 hρ.2
  simp only [mutualInfo, binEntropy_zero, mul_zero, add_zero]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_mul]
  linarith [mul_le_mul_of_nonneg_left (negMulLog_le_one_sub_self hp.1) hρ.1,
    negMulLog_le_one_sub_self (sub_nonneg.mpr hm),
    mul_nonneg hp.1 (negMulLog_nonneg (sub_nonneg.mpr hρ.2) (sub_le_self 1 hρ.1))]

theorem mi_selective {ε : ℝ} (hε : 0 < ε) : Selective (miLaw ε) (min ε 1) := by
  intro p hp
  exact (selective_cost hp ⟨le_min hε.le zero_le_one, min_le_right ε 1⟩).trans (min_le_left ε 1)

end Oversight
