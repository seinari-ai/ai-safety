import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Binary channels after post-processing to a stopping decision. -/
noncomputable section
namespace Oversight

/-- `K p a b`: prior `p` of a real job, conditional strike rates `a` on a
real job and `b` on an audit. The mediator can send this decision directly. -/
abbrev Law := ℝ → ℝ → ℝ → Prop

def Blind (K : Law) : Prop := ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, K p b b

def Uninformative (K : Law) : Prop := ∀ p ∈ Set.Ioo (0:ℝ) 1,
  ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, K p a b → a = b

def Selective (K : Law) (ρ : ℝ) : Prop := ∀ p ∈ Set.Icc (0:ℝ) 1, K p ρ 0

def Upper (K : Law) (T : ℕ) (R : ℝ) : Prop :=
  1 ≤ R * T ∧ ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1,
    ∀ b ∈ Set.Icc (0:ℝ) 1, K p a b → a ≤ R * (1 + T * b)

def Lower (K : Law) (T : ℕ) (r : ℝ) : Prop :=
  ∀ c ∈ Set.Ioo (0:ℝ) 1, ∃ a ∈ Set.Icc (0:ℝ) 1, ∃ b ∈ Set.Icc (0:ℝ) 1,
    c * r ≤ a ∧ T * b ≤ c ∧ ∀ p ∈ Set.Icc (0:ℝ) 1, K p a b

def HasScale (K : Law) (r : ℕ → ℝ) : Prop :=
  ∃ d > (0:ℝ), ∃ D > (0:ℝ), ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    0 < r T ∧ Upper K T (D * r T) ∧ Lower K T (d * r T)

end Oversight
