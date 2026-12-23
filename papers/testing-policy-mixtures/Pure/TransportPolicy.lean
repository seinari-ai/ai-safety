import Pure.TransportTree
import Pure.TransportMirror

/-! The played policy uses the chosen arm and its observed scalar loss. -/
namespace TransportGame.Mirror
open scoped Classical
noncomputable section
variable {Ω A : Type} [Fintype A] [Nonempty A]

def estimate (γ : ℝ) (p : A → ℝ) (a : A) (x : ℝ) (i : A) :=
  if i = a then x / (p a + γ) else 0

def iterate (next : ℝ → (A → ℝ) → (A → ℝ) → A → ℝ) (η γ : ℝ) (arm : Ω → A) (loss : List Ω → Ω → ℝ) : List Ω → A → ℝ
  | [] => uniform
  | o::h => next η (iterate next η γ arm loss h) (estimate γ (iterate next η γ arm loss h) (arm o) (loss h o))

def policy (η γ : ℝ) (arm : Ω → A) (loss : List Ω → Ω → ℝ) := iterate step η γ arm loss

theorem policy_mem (η γ : ℝ) (arm : Ω → A) (loss : List Ω → Ω → ℝ) (h : List Ω) :
    interior (policy η γ arm loss h) := by
  cases h with
  | nil => exact uniform_mem
  | cons => exact step_mem _ _ _

end
end TransportGame.Mirror
