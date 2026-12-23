import Approx.SignCube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # First variation of a bounded perturbation of the sign cube -/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.Ball
open JL Walsh

variable {X : Type*} [DecidableEq X] [Fintype X] {U : Mat X}

def err (x : ℝ) := sin x - x
def slope (x : ℝ) := cos x - 1

theorem taylor (x y : ℝ) : |err x - err y - (x-y)*slope x| ≤ (x-y)^2 := by
  have hh : ∃ z, |z-x| ≤ |x-y| ∧ sin x - sin y = (x-y)*cos z := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨z,⟨hz,hz'⟩,he⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
        (fun t _ => hasDerivAt_sin t)
      rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
      exact ⟨z,by rw [abs_of_nonneg (sub_nonneg.mpr hz.le),abs_of_neg (sub_neg.mpr h)]; linarith,
        by linarith⟩
    · exact ⟨x,by simp,by simp [h]⟩
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun t _ => hasDerivAt_sin t)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    exact ⟨z,by rw [abs_of_neg (sub_neg.mpr hz'),abs_of_pos (sub_pos.mpr h)]; linarith,
      by linarith⟩
  obtain ⟨z,hz,he⟩ := hh
  rw [show err x - err y - (x-y)*slope x = (x-y)*(cos z - cos x) by unfold err slope; linarith,
    abs_mul,← sq_abs (x-y),pow_two]
  exact mul_le_mul_of_nonneg_left ((abs_cos_sub_cos_le z x).trans hz) (abs_nonneg _)

theorem slope_le (x : ℝ) : (slope x)^2 ≤ x^2 := by
  have hh : |slope x| ≤ |x| := by simpa [slope] using abs_cos_sub_cos_le x 0
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

def phase (U : Mat X) (s : Finset X) (j : X) := act U (bit s) j / 64

def rest (U : Mat X) (s : Finset X) (j : X) := err (phase U s j)

theorem odd (U : Mat X) (s : Finset X) (j : X) : rest U sᶜ j = -rest U s j := by
  have h (i : X) : bit sᶜ i = -bit s i := by unfold bit; simp; split <;> simp
  simp [rest,err,phase,act,dot,h,neg_div,sub_eq_add_neg,add_comm]

theorem flips (U : Mat X) (s : Finset X) (i j : X) :
    phase U s j - phase U (flip i s) j = 2 * bit s i * (U j i / 64) := by
  simp only [phase,act,dot,← sub_div,← sum_sub_distrib,flip_bit]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl]; ring
  intro k _ hk; simp [hk]

def first (U : Mat X) (s : Finset X) (i j : X) := bit s i * (U j i / 64) * slope (phase U s j)

theorem remainder (U : Mat X) (s : Finset X) (i j : X) :
    |changeAt (fun t => rest U t j) i s - first U s i j| ≤ 2*(U j i / 64)^2 := by
  have h := taylor (phase U s j) (phase U (flip i s) j)
  rw [flips] at h
  have hi : (bit s i)^2 = 1 := by unfold bit; split <;> norm_num
  rw [mul_pow,mul_pow,hi] at h
  unfold changeAt rest first
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

omit [DecidableEq X] in
theorem compare_sq (h : Good U) (x : Vector X) (i : X) :
    (∑ j, |x j| * (U j i)^2)^2 ≤ ∑ j, (x j)^2 * (U j i)^2 := by
  have hc : (∑ j, (U j i)^2) ≤ 1 := by simp_rw [h.flip _ i]; exact h.row i
  have he (j : X) : |x j| * (U j i)^2 = (|x j| * U j i) * U j i := by ring
  simp_rw [he]
  apply (sum_mul_sq_le_sq_mul_sq univ (fun j => |x j| * U j i) (fun j => U j i)).trans
  simp only [mul_pow,sq_abs]
  exact mul_le_of_le_one_right (sum_nonneg fun _ _ => by positivity) hc

end ConvexReports.Approx.Ball
