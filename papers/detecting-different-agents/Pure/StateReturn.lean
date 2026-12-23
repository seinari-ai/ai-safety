import Pure.ControlledParity
import Pure.ControlledExperiment
import Mathlib.Tactic.Linarith

/-! Marker channels. The j-step predictive column starts at the marker;
its recursion needs precisely the positive-lag normalized returns. -/
namespace Controlled.State
open Matrix Sharp Machine
noncomputable section
variable {S U : Type} [Fintype S] [Fintype U]

structure Marked (P : Machine Bool Bool S) (u : ℝ) where
  T : Matrix S S ℝ
  atMark : S
  b : S → ℝ
  ones : T *ᵥ 1 = 1
  mean : ∀ x, P.initial ⬝ᵥ T *ᵥ x = P.initial ⬝ᵥ x
  norm : P.initial ⬝ᵥ b = 1
  split : ∀ x v, P.act x v = (1/2 : ℝ) • T *ᵥ v + (sign x * u * (T *ᵥ v) atMark) • b

namespace Marked
variable {P : Machine Bool Bool S} {Q : Machine Bool Bool U} {u : ℝ}
  (r : Marked P u) (s : Marked Q u)

def lag (k : ℕ) := ((r.T.mulVecLin ^ k) r.b) r.atMark

def forecast (j : ℕ) (w : Word) := ((r.T.mulVecLin ^ j) (column P.act 1 w)) r.atMark

@[simp] theorem nil (j) : r.forecast j [] = 1 := by
  have h : (r.T.mulVecLin ^ j) 1 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',Module.End.mul_apply,ih,mulVecLin_apply,r.ones]
  simp [forecast,column,h]

theorem cons (j : ℕ) (x : Bool × Bool) (w : Word) :
    r.forecast j (x::w) = 1/2 * r.forecast (j+1) w + sign x * u * r.forecast 1 w * r.lag j := by
  simp only [forecast,column,r.split,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pow_succ,Module.End.mul_apply,pow_zero,Module.End.one_apply,lag,mulVecLin_apply]

theorem law (x : Bool × Bool) (w : Word) :
    P.law (x::w) = 1/2 * P.law w + sign x * u * r.forecast 1 w := by
  change P.initial ⬝ᵥ column P.act 1 (x::w) = 1/2 * (P.initial ⬝ᵥ column P.act 1 w) + _
  rw [column,r.split,dotProduct_add,dotProduct_smul,dotProduct_smul,r.mean,r.norm]
  simp [forecast]

variable {L : ℕ} (same : ∀ j, 0 < j → j < L → r.lag j = s.lag j)
include same

theorem early (w : Word) (j : ℕ) (p : 0 < j) (h : j + w.length ≤ L) :
    r.forecast j w = s.forecast j w := by
  induction w generalizing j with
  | nil => simp
  | cons x w ih =>
    simp only [List.length_cons] at h
    rw [cons,cons,same j p (by omega),ih (j+1) (by omega) (by omega),ih 1 (by omega) (by omega)]

theorem agree (w : Word) (h : w.length ≤ L) : P.law w = Q.law w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.length_cons] at h
    rw [r.law,s.law,ih (by omega),r.early s same w 1 (by omega) (by omega)]

theorem gap (w : Word) (j : ℕ) (p : 0 < j) (h : j+w.length = L) (x : Bool × Bool) :
    r.forecast j (w++[x]) - s.forecast j (w++[x]) =
      (1/2 : ℝ)^w.length * (sign x*u) * (r.lag L - s.lag L) := by
  induction w generalizing j with
  | nil => simp only [List.length_nil,add_zero] at h; subst j; simp [cons]; ring
  | cons y w ih =>
    simp only [List.length_cons] at h
    rw [List.cons_append,cons,cons,same j p (by omega),r.early s same (w++[x]) 1 (by omega)
      (by simp; omega),add_sub_add_right_eq_sub,← mul_sub,ih (j+1) (by omega) (by omega),List.length_cons,pow_succ]; ring

theorem witness (hu : u ≠ 0) (p : 0 < L) (ne : r.lag L ≠ s.lag L) :
    ∃ w : Word, w.length = L+1 ∧ P.law w ≠ Q.law w := by
  let x := (false,false)
  let w : Word := List.replicate (L-1) x
  have len : w.length = L-1 := by simp [w]
  refine ⟨x::(w++[x]),by simp [len]; omega,?_⟩
  rw [← sub_ne_zero,r.law,s.law,r.agree s same _ (by simp [len]; omega),add_sub_add_left_eq_sub,← mul_sub,
    r.gap s same w 1 (by omega) (by omega) x]
  have a : sign x ≠ 0 := by simp [x,sign]
  exact mul_ne_zero (mul_ne_zero a hu) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero a hu))
    (sub_ne_zero.mpr ne))

#print axioms witness
end Marked
end
end Controlled.State
