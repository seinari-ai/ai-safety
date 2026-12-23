import Unlearning.Dynamics
import Mathlib.Data.ZMod.Basic

namespace Unlearning.Checks

/-- Sorted by input point, not by value. Count the occupied answer bins. -/
def five (a b : ZMod 5) := [0,a,2*a,b,-b].eraseDups.length
def four (a b : ZMod 5) := [0,a,b,2*a+2*b].eraseDups.length

theorem five_exact : (∀ a b, five a b ≤ 4) ∧ five 1 2 = 4 := by decide +kernel
theorem four_exact : (∀ a b, four a b ≤ 3) ∧ four 1 2 = 3 := by decide +kernel

open Gate
noncomputable def pairRisk (a b : ℝ) := loss 1 (step 1 a 0) + loss 1 (step 2 b 0)

theorem two_rates : pairRisk 1 (1/4) = 0 := by
  simp only [pairRisk, loss, step, sample_deriv]
  ring

theorem shared_rate (t : ℝ) :
    9/17 ≤ pairRisk t t ∧ (pairRisk t t = 9/17 ↔ t = 5/17) := by
  have eq : pairRisk t t = 9/17 + 17*(t-5/17)^2 := by
    simp only [pairRisk, loss, step, sample_deriv]
    ring
  rw [eq]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  simp [sub_eq_zero]
end Unlearning.Checks
