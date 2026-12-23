import Pure.TransportGame
import Pure.TransportTree

/-! Categorical feedback. A turn observes the entire returned symbol; the
Boolean flag records whether the query used the supplied or live channel. -/
namespace TransportGame.Categorical
open Finset
noncomputable section
abbrev Turn (X G D : Type) := X × G × Bool × D
abbrev Cell (X D : Type) := X × D × Bool
variable {X G D : Type} (K : G → X → D → ℝ) (y : X → D → ℝ)

def law : X × Option G → D → ℝ
  | (x,none) => y x
  | (x,some g) => K g x

def play (p : List (Turn X G D) → G → ℝ) (q : List (Turn X G D) → X → ℝ)
    (h : List (Turn X G D)) (o : Turn X G D) :=
  q h o.1 * p h o.2.1 * ((if o.2.2.1 then K o.2.1 o.1 o.2.2.2 else y o.1 o.2.2.2)/2)

def cell (o : Turn X G D) : Cell X D := (o.1,o.2.2.2,o.2.2.1)

def Valid [Fintype D] : Prop := ∀ a, law K y a ∈ stdSimplex ℝ D

def Fits [Fintype G] : Prop := ∃ p ∈ stdSimplex ℝ G, ∀ x a, ∑ g, p g * K g x a = y x a

def tv [Fintype D] (p q : D → ℝ) := (∑ a, |p a-q a|)/2

def Far [Fintype D] [Fintype G] (ε : ℝ) : Prop := ∀ p ∈ stdSimplex ℝ G,
  ∃ x, ε ≤ tv (fun a => ∑ g, p g * K g x a) (y x)

end
end TransportGame.Categorical
