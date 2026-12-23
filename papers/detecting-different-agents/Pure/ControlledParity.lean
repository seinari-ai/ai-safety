import Pure.ControlledHorizon
import Mathlib.Tactic.Ring

/-! A rank-one reset turns moment matching into a parity contrast.  The
machine reads an input bit and XORs it into the edge response. -/
namespace Controlled.Sharp
open Matrix Machine
noncomputable section

abbrev Word := List (Bool × Bool)

def sign (x : Bool × Bool) : ℝ := if x.1 = x.2 then 1 else -1

def parity : Word → ℝ
  | [] => 1
  | x :: w => sign x * parity w

theorem parity_ne (w : Word) : parity w ≠ 0 := by
  induction w with
  | nil => simp [parity]
  | cons x w ih => simp only [parity,sign]; split <;> simp [ih]

variable {S U : Type} [Fintype S] [Fintype U]

structure Reset (P : Machine Bool Bool S) (t : ℝ) where
  D : Module.End ℝ (S → ℝ)
  split : ∀ x v, P.act x v = ((row P.initial v)/2) • (1 : S → ℝ) + (sign x * t) • D v

namespace Reset
variable {P : Machine Bool Bool S} {Q : Machine Bool Bool U} {t : ℝ} (r : Reset P t) (s : Reset Q t)

def read (j : ℕ) := (row P.initial).comp (r.D ^ j)

def moment (j : ℕ) := r.read j 1

def run (j : ℕ) (w : Word) := r.read j (column P.act 1 w)

@[simp] theorem run_nil (j) : r.run j [] = r.moment j := rfl
@[simp] theorem run_zero (w) : r.run 0 w = P.law w := rfl

theorem run_cons (j : ℕ) (x : Bool × Bool) (w : Word) :
    r.run j (x::w) = P.law w/2 * r.moment j + sign x * t * r.run (j+1) w := by
  simp only [run,column,r.split,map_add,map_smul,smul_eq_mul,law,moment,read,pow_succ,
    LinearMap.comp_apply,Module.End.mul_apply]

/-- A first moment discrepancy survives exactly in the all-centered term.
Each reset removes at least one letter, so every term containing one cancels. -/
theorem contrast {L : ℕ} (eq : ∀ j, j < L → r.moment j = s.moment j)
    (w : Word) (j : ℕ) (h : j + w.length ≤ L) :
    r.run j w - s.run j w = parity w * t ^ w.length * (r.moment (j+w.length) - s.moment (j+w.length)) := by
  induction w generalizing j with
  | nil => simp [parity]
  | cons x w ih =>
    simp only [List.length_cons] at h
    have same : P.law w = Q.law w := by
      have u := ih 0 (by omega)
      rw [eq _ (by omega),sub_self,mul_zero,run_zero,run_zero] at u
      exact sub_eq_zero.mp u
    rw [run_cons,run_cons,same,eq j (by omega),add_sub_add_left_eq_sub,← mul_sub,
      ih (j+1) (by omega),List.length_cons,parity,pow_succ,show j+1+w.length=j+(w.length+1) by omega]
    ring

theorem match_short {L : ℕ} (eq : ∀ j, j < L → r.moment j = s.moment j)
    (w : Word) (h : w.length < L) : P.law w = Q.law w := by
  have u := r.contrast s eq w 0 (by omega)
  rw [eq _ (by omega),sub_self,mul_zero,run_zero,run_zero] at u
  exact sub_eq_zero.mp u

theorem first_gap {L : ℕ} (eq : ∀ j, j < L → r.moment j = s.moment j)
    (w : Word) (h : w.length = L) :
    P.law w - Q.law w = parity w * t ^ L * (r.moment L - s.moment L) := by
  simpa only [run_zero,h,zero_add] using r.contrast s eq w 0 (by omega)

#print axioms contrast
#print axioms first_gap
end Reset
end
end Controlled.Sharp
