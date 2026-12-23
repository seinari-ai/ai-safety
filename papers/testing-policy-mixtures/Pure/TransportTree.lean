import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-! Finite adaptive experiments. The head of a history is the latest observation. -/
namespace TransportGame
open Finset Real
noncomputable section
variable {Ω A : Type}

def total (f : List Ω → Ω → ℝ) : List Ω → ℝ
  | [] => 0
  | o::h => total f h + f h o

def tree [Fintype Ω] (w : List Ω → Ω → ℝ) (f : List Ω → ℝ) : ℕ → List Ω → ℝ
  | 0,h => f h
  | n+1,h => ∑ o, w h o * tree w f n (o::h)

def charge (η γ : ℝ) (p u : A → ℝ) (i : A) (L : ℝ) :=
  (u i + γ + η * √(p i)) * L / (p i + γ)

def excess [Fintype A] (η γ : ℝ) (p m : List Ω → A → ℝ) (u : A → ℝ)
    (arm : Ω → A) (loss : List Ω → Ω → ℝ) (h : List Ω) (o : Ω) :=
  charge η γ (p h) u (arm o) (loss h o) - ∑ i, u i * m h i

end
end TransportGame
