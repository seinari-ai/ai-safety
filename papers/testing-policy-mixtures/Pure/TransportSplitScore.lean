import Pure.TransportHistogram

/-! Four independent batches: the two tail contrasts cross without a
self-comparison bias. All arrays have fixed finite length. -/
namespace TransportGame.Pool.SplitScore
open Finset
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] {n : ℕ}

abbrev Quad (D : Type) := (D × D) × (D × D)

def quad (p q : D → ℝ) := pair (pair p q) (pair p q)

def above (a : D) (k : Fin n) (u : Fin n → D) : ℝ := if (k.val:ℝ) < hits u a then 1 else 0

def contrast (a : D) (k : Fin n) (u : Fin n → D × D) :=
  above a k (fun i => (u i).1) - above a k (fun i => (u i).2)

def score (u : Fin n → Quad D) := ∑ a : D, ∑ k : Fin n,
  contrast a k (fun i => (u i).1) * contrast a k (fun i => (u i).2)

def tail (p : D → ℝ) (a : D) (k : Fin n) := avg (iid p n) (above a k)

def energy (p q : D → ℝ) (a : D) (n : ℕ) := ∑ k : Fin n, (tail p a k - tail q a k)^2

end
end TransportGame.Pool.SplitScore
