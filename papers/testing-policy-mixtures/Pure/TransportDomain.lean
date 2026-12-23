import Pure.TransportMirror

/-! Closed convex restrictions of the simplex admitting the uniform start. -/
namespace TransportGame.Mirror
structure Domain (A : Type) [Fintype A] [Nonempty A] where
  carrier : Set (A → ℝ)
  closed : IsClosed carrier
  convex : Convex ℝ carrier
  simplex : carrier ⊆ stdSimplex ℝ A
  start : uniform ∈ carrier
end TransportGame.Mirror
