import Pure.UniversalPrior.Arithmetic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-! Edge-emitting hidden Markov sources. Branching here is a property of
observable words from a state, not of the latent transition graph. -/
namespace UniversalPrior.Hidden
open Finset
open scoped Classical

structure Chain (S : Type) [Fintype S] [Primcodable S] where
  initial : S → ℝ
  step : S → Bool → S → ℝ
  init_comp : Lower initial
  step_comp : Lower (fun z : S × Bool × S => step z.1 z.2.1 z.2.2)
  init_sum : ∑ s, initial s = 1
  sum : ∀ s, ∑ b, ∑ t, step s b t = 1

variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)
noncomputable section

def kernel (s : S) : Word → S → ℝ
  | [], t => if s = t then 1 else 0
  | b::y, t => ∑ u, c.step s b u * kernel u y t

def future (s : S) (x : Word) := ∑ t, kernel c s x t
def flow (y : Word) (t : S) := ∑ s, c.initial s * kernel c s y t
def law (y : Word) := ∑ t, flow c y t

def Reach (s t : S) := ∃ x, 0 < kernel c s x t
def Access (s : S) := ∃ y, 0 < flow c y s
def Closed (s : S) := ∀ t, Reach c s t → Reach c t s
def Split (s : S) := ∃ x y : Word, x.length = y.length ∧ x ≠ y ∧ 0 < future c s x ∧ 0 < future c s y
def Branch := ∃ s, Access c s ∧ Closed c s ∧ Split c s
def Predictive (s t : S) := ∀ x, future c s x = future c t x

theorem step_nonneg (s : S) (b : Bool) (t : S) : 0 ≤ c.step s b t := by
  obtain ⟨_,_,h,_⟩ := c.step_comp
  exact (val_nonneg _).trans (h (s,b,t) 0)

theorem init_nonneg (s : S) : 0 ≤ c.initial s := by
  obtain ⟨_,_,h,_⟩ := c.init_comp
  exact (val_nonneg _).trans (h s 0)

theorem kernel_nonneg (s : S) (x : Word) (t : S) : 0 ≤ kernel c s x t := by
  induction x generalizing s with
  | nil => rw [kernel]; split <;> norm_num
  | cons b x ih => rw [kernel]; exact sum_nonneg fun u _ => mul_nonneg (step_nonneg c _ _ _) (ih u)

theorem flow_nonneg (x : Word) (t : S) : 0 ≤ flow c x t :=
  sum_nonneg fun _ _ => mul_nonneg (init_nonneg c _) (kernel_nonneg c _ _ _)

theorem future_nonneg (s : S) (x : Word) : 0 ≤ future c s x := sum_nonneg fun _ _ => kernel_nonneg c _ _ _

@[simp] theorem kernel_self (s : S) : kernel c s [] s = 1 := by simp [kernel]
@[simp] theorem kernel_bit (s : S) (b : Bool) (t : S) : kernel c s [b] t = c.step s b t := by simp [kernel]
@[simp] theorem future_nil (s : S) : future c s [] = 1 := by simp [future,kernel]
@[simp] theorem flow_nil (t : S) : flow c [] t = c.initial t := by simp [flow,kernel]
@[simp] theorem law_nil : law c [] = 1 := by simp [law,c.init_sum]

theorem kernel_append (s : S) (x y : Word) (t : S) :
    kernel c s (x++y) t = ∑ u, kernel c s x u * kernel c u y t := by
  induction x generalizing s with
  | nil => simp [kernel]
  | cons b x ih =>
    simp only [List.cons_append,kernel,ih,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [sum_comm]

theorem flow_append (x y : Word) (t : S) :
    flow c (x++y) t = ∑ s, flow c x s * kernel c s y t := by
  simp only [flow,kernel_append,Finset.mul_sum,Finset.sum_mul,mul_assoc]; rw [sum_comm]

theorem future_append (s : S) (x y : Word) :
    future c s (x++y) = ∑ t, kernel c s x t * future c t y := by
  simp only [future,kernel_append,Finset.mul_sum]; rw [sum_comm]

theorem law_append (x y : Word) : law c (x++y) = ∑ t, flow c x t * future c t y := by
  simp only [law,flow_append,future,Finset.mul_sum]; rw [sum_comm]

theorem future_cons (s : S) (b : Bool) (x : Word) : future c s (b::x) = ∑ u, c.step s b u * future c u x := by
  simpa using future_append c s [b] x

theorem future_sum (s : S) : future c s [false] + future c s [true] = 1 := by
  simpa [future,Fintype.sum_bool,add_comm] using c.sum s

theorem future_step (s : S) (x : Word) : future c s (x++[false]) + future c s (x++[true]) = future c s x := by
  rw [future_append,future_append,← sum_add_distrib]; simp only [← mul_add,future_sum,mul_one]; rfl

theorem law_step (x : Word) : law c (x++[false]) + law c (x++[true]) = law c x := by
  rw [law_append,law_append,← sum_add_distrib]; simp only [← mul_add,future_sum,mul_one,law]

end
end UniversalPrior.Hidden
