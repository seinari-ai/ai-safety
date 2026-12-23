import Pure.UniversalPrior.TrueStages

/-! Computable nonnegative reals relative to the halting oracle.
The name is a single oracle function; its running time may depend on x and n. -/
namespace UniversalPrior.Oracle
variable {X : Type} [Primcodable X]

def ComputableReal (f : X → ℝ) : Prop :=
  ∃ a : X × ℕ → ℕ × ℕ, Computes a ∧ ∀ x n, |val (a (x,n)) - f x| ≤ 1 / ((n:ℝ)+1)

end UniversalPrior.Oracle
