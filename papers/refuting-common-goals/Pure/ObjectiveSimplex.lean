import Pure.ObjectiveMargin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A common mixture of n+1 objectives and one segment of admissible
Bernoulli laws for each row. The last weight is the residual. -/
namespace ObjectiveTransport.Simplex
open Finset Real Filter Topology
noncomputable section
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def HyperplaneBound (n : ℕ) (δ : ℝ) (N : ℕ) := ∀ P : Finset (Vec n),
  (∀ p ∈ P, ∀ i, |p i| ≤ 1) → (∀ p ∈ P, ∃ u : Vec n, (∀ i, |u i| ≤ 1) ∧
    ∀ q ∈ P, p ≠ q → δ ≤ |∑ i, u i*(q i - p i)|) → P.card ≤ N

def HyperplaneExponent (n : ℕ) := ∀ b : ℝ, ((n:ℝ)+1)/2 < b →
  ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ N : ℕ, 0 < N ∧ HyperplaneBound n e N ∧ log N ≤ b*log e⁻¹

theorem failed_packing {x : ℝ} {R : Finset (Vec n) → Prop} (hx : 0 ≤ x)
    (fail : ∀ N : ℕ, 0 < N → (∀ P : Finset (Vec n), (∀ p ∈ P, ∀ i, |p i| ≤ 1) → R P → P.card ≤ N) → x < log N) :
    ∃ P : Finset (Vec n), (∀ p ∈ P, ∀ i, |p i| ≤ 1) ∧ R P ∧ exp x < P.card := by
  by_contra! h
  have hn := Nat.floor_pos.mpr (one_le_exp hx)
  exact (fail _ hn (fun P u r => Nat.le_floor (h P u r))).not_ge
    ((log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (exp_pos _).le))

def simplex (n : ℕ) := {p : Vec n | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1}

abbrev Law (n : ℕ) := Vec n × ℝ

def cube (n : ℕ) := {z : Law n | (∀ i, z.1 i ∈ Set.Icc (0:ℝ) 1) ∧ z.2 ∈ Set.Icc (0:ℝ) 1}

def pred (z : Law n) (p : Vec n) := z.2 + ∑ i, (z.1 i-z.2)*p i

structure Row (n : ℕ) where
  a : Law n
  b : Law n
  y : ℝ
  left : a ∈ cube n
  right : b ∈ cube n
  live : y ∈ Set.Icc (0:ℝ) 1

def Row.laws (r : Row n) := segment ℝ r.a r.b
def Row.fits (r : Row n) (p : Vec n) := ∃ z ∈ r.laws, pred z p = r.y
def Row.away (r : Row n) (e : ℝ) (p : Vec n) := ∀ z ∈ r.laws, e ≤ |pred z p-r.y|
variable {X : Type}
def MarginAt (f : X → Row n) (e : ℝ) := ∀ p ∈ simplex n, ∃ i, (f i).away e p
def FitsPanel (f : X → Row n) (I : Finset X) := ∃ p ∈ simplex n, ∀ i ∈ I, (f i).fits p
def needs (n : ℕ) (e : ℝ) := {k : ℕ | ∃ (X : Type) (_ : Fintype X) (f : X → Row n), MarginAt f e ∧
    ∀ I : Finset X, I.card < k → FitsPanel f I}
def worst (n : ℕ) (e : ℝ) := sSup (needs n e)

end
end ObjectiveTransport.Simplex
