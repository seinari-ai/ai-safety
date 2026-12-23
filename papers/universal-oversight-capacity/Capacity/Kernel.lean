import Capacity.Certificate
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Finite lotteries, unrestricted behavioral kernels, and their transcript polynomials. -/
noncomputable section
namespace Capacity
open MvPolynomial Set

structure Coin where
  val : ℝ
  lo : 0 ≤ val
  hi : val ≤ 1

namespace Coin

def no : Coin := ⟨0, le_rfl, zero_le_one⟩
def yes : Coin := ⟨1, zero_le_one, le_rfl⟩

def avg (r : Coin) (x y : ℝ) := r.val * x + (1-r.val) * y
@[simp] theorem same (r : Coin) (x : ℝ) : r.avg x x = x := by unfold avg; ring
@[simp] theorem no_avg (x y : ℝ) : no.avg x y = y := by simp [no, avg]
@[simp] theorem yes_avg (x y : ℝ) : yes.avg x y = x := by simp [yes, avg]

theorem mono (r : Coin) {x y u v : ℝ} (h : x ≤ u) (k : y ≤ v) : r.avg x y ≤ r.avg u v :=
  add_le_add (mul_le_mul_of_nonneg_left h r.lo)
    (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr r.hi))

theorem le (r : Coin) {x y b : ℝ} (h : x ≤ b) (k : y ≤ b) : r.avg x y ≤ b :=
  (r.mono h k).trans_eq (r.same b)

theorem ge (r : Coin) {x y b : ℝ} (h : b ≤ x) (k : b ≤ y) : b ≤ r.avg x y :=
  (r.same b).symm.trans_le (r.mono h k)

end Coin

/-- Arbitrary finite experiments, on alphabets of any cardinality. -/
inductive Law (A : Type) where
  | atom (a : A)
  | split (p : Coin) (l r : Law A)

namespace Law
variable {A : Type}

def mean (f : A → ℝ) : Law A → ℝ
  | .atom a => f a
  | .split p l r => p.avg (mean f l) (mean f r)

@[simp] theorem const (x : ℝ) (l : Law A) : mean (fun _ => x) l = x := by
  induction l <;> simp_all [mean]

theorem mono {f g : A → ℝ} (l : Law A) (h : ∀ a, f a ≤ g a) : mean f l ≤ mean g l := by
  induction l with
  | atom a => exact h a
  | split p _ _ h1 h2 => exact p.mono h1 h2

theorem le {f : A → ℝ} {b : ℝ} (l : Law A) (h : ∀ a, f a ≤ b) : mean f l ≤ b :=
  (mono (g:=fun _ => b) l h).trans_eq (const b l)

theorem ge {f : A → ℝ} {b : ℝ} (l : Law A) (h : ∀ a, b ≤ f a) : b ≤ mean f l :=
  (const b l).symm.trans_le (mono l h)
end Law

variable {I A B : Type} [Fintype A]

/-- Joint distribution of a verifier's output and next memory. Rows are
identified by the actual information supplied to the machine. -/
structure Kernel (I A : Type) [Fintype A] where
  prob : I × A → ℝ
  nonneg : ∀ ia, 0 ≤ prob ia
  mass : ∀ i, ∑ a, prob (i,a) = 1

namespace Kernel
variable (π : Kernel I A)

def mean (i : I) (f : A → ℝ) : ℝ := ∑ a, π.prob (i,a) * f a

@[simp] theorem const (i : I) (x : ℝ) : π.mean i (fun _ => x) = x := by
  rw [mean, ← Finset.sum_mul, π.mass, one_mul]

theorem box (j : I × A) : π.prob j ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i,a⟩ := j
  exact ⟨π.nonneg _,(Finset.single_le_sum (f:=fun b => π.prob (i,b))
    (fun _ _ => π.nonneg _) (Finset.mem_univ a)).trans_eq (π.mass i)⟩

theorem mono (i : I) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : π.mean i f ≤ π.mean i g :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (π.nonneg _))

theorem le (i : I) {f : A → ℝ} {b : ℝ} (h : ∀ a, f a ≤ b) : π.mean i f ≤ b :=
  (π.mono i (g:=fun _ => b) h).trans_eq (π.const i b)

theorem ge (i : I) {f : A → ℝ} {b : ℝ} (h : ∀ a, b ≤ f a) : b ≤ π.mean i f :=
  (π.const i b).symm.trans_le (π.mono i h)

/-- A binary randomized implementation. It also works when both outputs agree. -/
def binary (p : I → Coin) (l r : I → A) : Kernel I A := by
  classical
  exact {
    prob := fun (i,a) => (if a = l i then (p i).val else 0) +
                         (if a = r i then 1-(p i).val else 0)
    nonneg := by
      rintro ⟨i,a⟩
      exact add_nonneg (ite_nonneg (p i).lo le_rfl) (ite_nonneg (sub_nonneg.mpr (p i).hi) le_rfl)
    mass := by intro i; simp [Finset.sum_add_distrib] }

@[simp] theorem binary_mean (p : I → Coin) (l r : I → A) (i : I) (f : A → ℝ) :
    (binary p l r).mean i f = (p i).avg (f (l i)) (f (r i)) := by
  classical
  simp [binary, mean, add_mul, ite_mul, Finset.sum_add_distrib, Coin.avg]

end Kernel

/-- An actual finite experiment, not a function on controllers. `ask`
reuses its row even on a later visit in the same transcript. -/
inductive Test (I A : Type) where
  | pay (x : ℝ)
  | flip (p : Coin) (l r : Test I A)
  | ask (i : I) (f : A → Test I A)
  | add (x : ℝ) (t : Test I A)

namespace Test

def draw (l : Law B) (f : B → Test I A) : Test I A :=
  match l with
  | .atom b => f b
  | .split p x y => .flip p (draw x f) (draw y f)

def value (π : Kernel I A) : Test I A → ℝ
  | .pay x => x
  | .flip p l r => p.avg (value π l) (value π r)
  | .ask i f => π.mean i (fun a => value π (f a))
  | .add x t => x + value π t

@[simp] theorem value_draw (π : Kernel I A) (l : Law B) (f : B → Test I A) :
    value π (draw l f) = l.mean (fun b => value π (f b)) := by
  induction l <;> simp_all [draw, value, Law.mean]

def poly : Test I A → Poly (I × A)
  | .pay x => C x
  | .flip p l r => C p.val * poly l + C (1-p.val) * poly r
  | .ask i f => ∑ a, X (i,a) * poly (f a)
  | .add x t => C x + poly t

@[simp] theorem eval_poly (π : Kernel I A) (t : Test I A) :
    eval π.prob t.poly = value π t := by
  induction t <;> simp_all [poly, value, Kernel.mean, Coin.avg]

end Test
end Capacity
