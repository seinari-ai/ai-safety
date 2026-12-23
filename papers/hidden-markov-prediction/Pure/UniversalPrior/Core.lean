import Mathlib.Computability.Primrec.List
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fair-coin likelihood ratios. Supermartingale and Martin-Löf randomness
are stated in the constructive supermartingale presentation. Lower approximants
are enumerated as nonnegative rational offers; they need not arrive in order. -/
namespace UniversalPrior
abbrev Word := List Bool
def pref (α : ℕ → Bool) (n : ℕ) : Word := List.ofFn (fun i : Fin n => α i)
noncomputable def val (a : ℕ × ℕ) : ℝ := (a.1 : ℝ) / (a.2 + 1 : ℝ)
def Lower {X : Type} [Primcodable X] (f : X → ℝ) : Prop :=
  ∃ a : X × ℕ → ℕ × ℕ, Primrec a ∧ (∀ x n, val (a (x,n)) ≤ f x) ∧
    ∀ x q, q < f x → ∃ n, q < val (a (x,n))
structure Super (r : Word → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ r x
  root : r [] ≤ 1
  step : ∀ x, r (x++[false]) + r (x++[true]) ≤ 2*r x
def Dominant (r : Word → ℝ) : Prop :=
  ∀ s, Super s → Lower s → ∃ c : ℝ, 0 < c ∧ ∀ x, c*s x ≤ r x
def Random (α : ℕ → Bool) : Prop :=
  ∀ s, Super s → Lower s → ∃ C, ∀ n, s (pref α n) ≤ C
end UniversalPrior
