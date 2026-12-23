import Pure.TransportDomain

/-! Constrained square-root mirror descent on any closed convex subdomain
of the finite simplex containing the uniform law. -/
namespace TransportGame.Mirror.Domain
open Real Finset Filter
open scoped Topology Classical
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] (D : Domain A)

def objective (v q : A → ℝ) := ∑ i, (v i * q i - 2 * √(q i))

theorem minimum (v : A → ℝ) : ∃ q ∈ D.carrier, IsMinOn (objective v) D.carrier q := by
  refine ((isCompact_stdSimplex ℝ A).of_isClosed_subset D.closed D.simplex).exists_isMinOn
    ⟨uniform,D.start⟩ (Continuous.continuousOn ?_)
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_apply i)).sub
    (continuous_const.mul (continuous_sqrt.comp (continuous_apply i)))

def step (η : ℝ) (p l : A → ℝ) := (D.minimum (fun i => 1 / √(p i) + η*l i)).choose

theorem step_min (η : ℝ) (p l : A → ℝ) : D.step η p l ∈ D.carrier ∧
    IsMinOn (objective (fun i => 1 / √(p i) + η*l i)) D.carrier (D.step η p l) :=
  (D.minimum _).choose_spec

end
end TransportGame.Mirror.Domain
