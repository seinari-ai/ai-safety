import Pure.TransportGame
import Pure.TransportTree

/-! A signed-row player and a goal player receive opposite bits. -/
namespace TransportGame
open Finset Real
noncomputable section
abbrev Turn (X G : Type) := (X × Bool) × G × Bool
variable {X G : Type} (K : G → X → ℝ) (y : X → ℝ)

def score (r : X × Bool) (g : G) := (1 + entry K y r g)/2

def play (p : List (Turn X G) → G → ℝ) (q : List (Turn X G) → X × Bool → ℝ)
    (h : List (Turn X G)) (o : Turn X G) :=
  q h o.1 * p h o.2.1 * (if o.2.2 then score K y o.1 o.2.1 else 1-score K y o.1 o.2.1)

end
end TransportGame
