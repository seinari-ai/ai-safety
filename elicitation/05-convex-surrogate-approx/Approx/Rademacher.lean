import Approx.Leverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A centered quadratic exponential bound for uniform signs

Condition on one sign, use cosh, and increase the parameter for the
remaining sum. The induction spends the change in the square of the
energy. Both signs of the parameter are allowed.
-/

noncomputable section
open Real Finset
open scoped Classical
namespace ConvexReports.Approx.JL

variable {I : Type*}

theorem step {c v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hc : |c| *(v+w) ≤ 1/4) :
    |c + 2*c^2*w| *v ≤ 1/4 ∧
    2*c^2*w*v + 4*(c+2*c^2*w)^2*v^2 ≤ 4*c^2*(v+w)^2 := by
  have ha := abs_nonneg c
  have hh : |c| *v ≤ 1/4 := by linarith [mul_nonneg ha hw]
  have hu : |c| *w ≤ 1/4 := by linarith [mul_nonneg ha hv]
  constructor
  · have h := abs_add_le c (2*c^2*w)
    rw [abs_of_nonneg (show 0 ≤ 2*c^2*w by positivity)] at h
    apply le_trans (mul_le_mul_of_nonneg_right h hv)
    have hg := mul_le_mul_of_nonneg_right hh (show 0 ≤ |c| *w by positivity)
    rw [mul_mul_mul_comm,← pow_two,sq_abs] at hg
    linarith [mul_nonneg ha hw]
  have hg : 2 + 16*(c*v) + 16*(c^2*w*v) ≤ 8 := by
    have hk := mul_le_mul hu hh (by positivity) (by norm_num)
    rw [mul_mul_mul_comm,← pow_two,sq_abs] at hk
    linarith [mul_le_mul_of_nonneg_right (le_abs_self c) hv]
  have hb := mul_le_mul_of_nonneg_left hg (show 0 ≤ c^2*w*v by positivity)
  linarith only [hb,show 0 ≤ c^2*w^2 by positivity]

theorem split (c a b v : ℝ) :
    exp (c*((b-a)^2 - (v+a^2))) + exp (c*((b+a)^2 - (v+a^2))) ≤
    2 * exp (2*c^2*a^2*v) * exp ((c+2*c^2*a^2)*(b^2-v)) := by
  rw [show c*((b-a)^2 - (v+a^2)) = c*(b^2-v) + -(2*c*a*b) by ring,
    show c*((b+a)^2 - (v+a^2)) = c*(b^2-v) + 2*c*a*b by ring,exp_add,exp_add,
    ← mul_add,add_comm (exp _),mul_assoc 2 (exp _),← exp_add]
  have h := cosh_le_exp_half_sq (2*c*a*b)
  rw [cosh_eq] at h
  calc
    _ ≤ exp (c*(b^2-v)) * (2 * exp ((2*c*a*b)^2/2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_nonneg _)
    _ = _ := by rw [mul_left_comm,← exp_add]; congr 2; ring

variable [DecidableEq I]

def draw (x : Vector I) (s t : Finset I) : ℝ := ∑ i ∈ s, if i ∈ t then x i else -x i

theorem centered (x : Vector I) (s : Finset I) (c : ℝ)
    (hc : |c| * (∑ i ∈ s, (x i)^2) ≤ 1/4) :
    ∑ t ∈ s.powerset, exp (c*((draw x s t)^2 - ∑ i ∈ s, (x i)^2)) ≤
    (#s.powerset:ℝ) * exp (4*c^2*(∑ i ∈ s, (x i)^2)^2) := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [draw]
  | @insert i s hi ih =>
    let v := ∑ k ∈ s, (x k)^2
    let a := x i
    have he : ∑ k ∈ insert i s, (x k)^2 = v + a^2 := (sum_insert hi).trans (add_comm ..)
    rw [he] at hc ⊢
    obtain ⟨hl,hu⟩ := step (show 0 ≤ v from sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg a) hc
    let b := c+2*c^2*a^2
    rw [sum_powerset_insert hi,← sum_add_distrib]
    calc
      _ ≤ ∑ t ∈ s.powerset, 2 * exp (2*c^2*a^2*v) * exp (b*((draw x s t)^2-v)) := by
        apply sum_le_sum; intro t ht
        have ht' := mem_powerset.mp ht
        have hn : i ∉ t := fun h => hi (ht' h)
        have hu : draw x (insert i s) t = draw x s t - a := by
          simp [draw,sum_insert hi,hn,a,sub_eq_add_neg,add_comm]
        have hv : draw x (insert i s) (insert i t) = draw x s t + a := by
          unfold draw; rw [sum_insert hi,if_pos (mem_insert_self ..),add_comm]
          congr 1
          exact sum_congr rfl fun j hj => by simp [show j ≠ i from fun h => hi (h ▸ hj)]
        rw [hu,hv]; exact split c a (draw x s t) v
      _ ≤ 2 * exp (2*c^2*a^2*v) * (#s.powerset * exp (4*b^2*v^2)) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ih b hl) (by positivity)
      _ ≤ _ := by
        rw [card_powerset,card_powerset,card_insert_of_notMem hi,pow_succ]; push_cast
        calc
          _ = 2^#s * 2 * exp (2*c^2*a^2*v + 4*b^2*v^2) := by rw [exp_add]; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (by positivity)

end ConvexReports.Approx.JL
