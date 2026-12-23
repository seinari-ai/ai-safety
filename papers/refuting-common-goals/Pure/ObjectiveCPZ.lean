import Pure.ObjectiveObstruction

/-! A common proof of the minimum-distance exponent in every ambient dimension
at least two. The plane recovers Cohen–Pohoata–Zakharov,
Invent. Math. 240 (2025), Corollary 1.2. -/
namespace ObjectiveTransport.Triple
open CPZProof Filter Real Topology

theorem no_sparse {dim : ℕ} [NeZero dim] {d : ℝ}
    (hd : ((dim:ℝ)+2)/2 < d) (w : WideSparse dim d) : False :=
  no_sparse_all hd w

theorem hyperplane (m : ℕ) [NeZero m] : Simplex.HyperplaneExponent (m+1) :=
  hyperplane_all

theorem four_objective_incidence : Simplex.HyperplaneExponent 3 := hyperplane 2

theorem cpz : CPZ := planar (hyperplane 1)

theorem sharp_exponent :
    Tendsto (fun e : ℝ => log (worst e) / log e⁻¹) (𝓝[>] 0) (𝓝 (3/2)) := exponent cpz

#print axioms hyperplane
#print axioms four_objective_incidence
#print axioms cpz
#print axioms sharp_exponent
end ObjectiveTransport.Triple
