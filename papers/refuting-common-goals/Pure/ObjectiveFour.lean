import Pure.ObjectiveSimplexTransfer
import Pure.ObjectiveWedgeOrient
import Pure.ObjectiveStripBound
import Pure.ObjectiveWedgeUpper

/-! Four objectives, one common mixture, one arbitrary correlated Bernoulli
segment per row. A strip of affine exceptions preserves exponent two. -/
namespace ObjectiveTransport.Simplex
open Triple.CPZProof.Slice Real Filter Topology

theorem four_wedges : WedgeExponent 3 := by
  by_contra bad
  obtain ⟨d,hd,w⟩ := wedge_orient bad
  exact no_wedge terminal_bound hd w

theorem four_objectives :
    Tendsto (fun e : ℝ => log (worst 3 e)/log e⁻¹) (𝓝[>] 0) (𝓝 2) := by
  convert transfer 2 four_wedges using 1
  norm_num

#print axioms four_wedges
#print axioms four_objectives
end ObjectiveTransport.Simplex
