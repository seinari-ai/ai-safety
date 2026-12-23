import Pure.TransportConstrained
import Pure.TransportRowIX

/-! One estimate at the observed symbol and flag; the sampling denominator
uses the row probability divided by the alphabet size. -/
namespace TransportGame.Categorical
open scoped Classical
noncomputable section
variable {X D Ω : Type} [Fintype X] [Fintype D] [Nonempty X] [Nonempty D]

def estimate (γ : ℝ) (v : Cell X D → ℝ) (a i : Cell X D) :=
  if i = a then 1 / (radius v a + γ) else 0

def policy (η γ : ℝ) (a : Ω → Cell X D) : List Ω → Cell X D → ℝ
  | [] => Mirror.uniform
  | o::h => (rows X D).step η (policy η γ a h) (estimate γ (policy η γ a h) (a o))

theorem policy_mem (η γ : ℝ) (a : Ω → Cell X D) (h : List Ω) :
    policy η γ a h ∈ (rows X D).carrier ∧ Mirror.interior (policy η γ a h) := by
  cases h with
  | nil => exact ⟨(rows X D).start,Mirror.uniform_mem⟩
  | cons => exact (rows X D).step_mem _ _ _

end
end TransportGame.Categorical
