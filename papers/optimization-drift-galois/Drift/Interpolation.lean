import Drift.Policy
import Mathlib.LinearAlgebra.Lagrange

/-! # Finite interpolation versus uniform realization

Degrees are strict upper bounds, with zero polynomial of degree bottom.
The covariate is acceptance odds, not the log odds. -/

noncomputable section
open Polynomial Real Finset
namespace Drift

abbrev Poly := Polynomial ℝ

def score (p : Poly) (x : ℝ) : ℝ := p.eval (exp x)

@[simp] theorem score_zero : score 0 = 0 := funext fun _ => eval_zero
@[simp] theorem score_add (p q : Poly) : score (p+q) = score p + score q :=
  funext fun _ => eval_add
@[simp] theorem score_neg (p : Poly) : score (-p) = -score p := funext fun _ => eval_neg _ _
@[simp] theorem score_monomial (c : ℝ) (n : ℕ) :
    score (C c * X^n) = fun x => c * exp x ^ n := by
  ext x; simp [score]

theorem score_injective : Function.Injective score := by
  intro p q h
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective exp_injective).mono
  rintro _ ⟨x, rfl⟩
  exact congrFun h x

/-- One induction principle for compiling polynomials to any additive update language. -/
theorem compile_poly (P : (ℝ → ℝ) → Prop) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (p : Poly)
    (hm : ∀ (c : ℝ) (n : ℕ), (n : WithBot ℕ) ≤ p.degree → P (fun x => c * exp x ^ n)) : P (score p) := by
  have e : score p = ∑ i ∈ p.support, score (C (p.coeff i) * X^i) := by
    ext x
    rw [Finset.sum_apply]
    unfold score
    rw [← eval_finsetSum, ← p.as_sum_support_C_mul_X_pow]
  rw [e]
  refine sum_induction _ P ha hz ?_
  intro i hi
  rw [score_monomial]
  exact hm _ i (le_degree_of_ne_zero (mem_support_iff.mp hi))

theorem interpolate_on (A : Finset ℝ) (f : ℝ → ℝ) :
    ∃ p : Poly, p.degree < (A.card : WithBot ℕ) ∧ ∀ x ∈ A, score p x = f x := by
  classical
  exact ⟨Lagrange.interpolate A exp f, Lagrange.degree_interpolate_lt f exp_injective.injOn,
    fun _ h => Lagrange.eval_interpolate_at_node f exp_injective.injOn h⟩

/-- Either we have `d` independent reference nodes or we already cover the input.
The index type can be infinite, and node values can repeat. -/
theorem anchors {I : Type} (x : I → ℝ) (d : ℕ) :
    ∃ A : Finset I, A.card ≤ d ∧ Set.InjOn x A ∧
      (A.card = d ∨ ∀ i, ∃ j ∈ A, x j = x i) := by
  classical
  induction d with
  | zero => exact ⟨∅, by simp⟩
  | succ d ih =>
    obtain ⟨A, ha, hinj, h⟩ := ih
    by_cases hall : ∀ i, ∃ j ∈ A, x j = x i
    · exact ⟨A, ha.trans d.le_succ, hinj, Or.inr hall⟩
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have hiA : i ∉ A := fun h => hi ⟨i, h, rfl⟩
    refine ⟨insert i A, (card_insert_le _ _).trans (Nat.succ_le_succ ha), ?_, Or.inl ?_⟩
    · rw [coe_insert, Set.injOn_insert hiA]
      exact ⟨hinj, hi⟩
    · rw [card_insert_of_notMem hiA, h.resolve_right hall]

theorem polynomial_descent {I : Type} (x y : I → ℝ) (d : ℕ)
    (h : ∀ A : Finset I, A.card ≤ d + 1 →
      ∃ p : Poly, p.degree < (d : WithBot ℕ) ∧ ∀ i ∈ A, score p (x i) = y i) :
    ∃ p : Poly, p.degree < (d : WithBot ℕ) ∧ ∀ i, score p (x i) = y i := by
  classical
  obtain ⟨A, ha, hinj, hA⟩ := anchors x d
  obtain ⟨p, hp, hAp⟩ := h A (ha.trans d.le_succ)
  refine ⟨p, hp, fun i => ?_⟩
  obtain ⟨q, hq, hAq⟩ := h (insert i A) ((card_insert_le _ _).trans (Nat.succ_le_succ ha))
  have eq : ∀ j ∈ A, score p (x j) = score q (x j) := fun j hj =>
    (hAp j hj).trans (hAq j (mem_insert_of_mem hj)).symm
  refine Eq.trans ?_ (hAq i (mem_insert_self _ _))
  rcases hA with hc | hc
  · have hi : Set.InjOn (exp ∘ x) A := fun _ ha _ hb he => hinj ha hb (exp_injective he)
    have e : p = q := eq_of_degrees_lt_of_eval_index_eq A hi (hc.symm ▸ hp) (hc.symm ▸ hq) eq
    rw [e]
  · obtain ⟨j, hj, he⟩ := hc i
    rw [← he]
    exact eq j hj

end Drift
