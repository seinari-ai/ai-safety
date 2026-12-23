import Pure.ObjectiveSimplexFamily
import Pure.ObjectiveTraceAsymptotic

/-! One long coordinate and k independent short coordinates yield the
lower exponent (k+2)/2 for k+2 supplied objectives, at every small margin. -/
namespace ObjectiveTransport.Simplex
open Real Filter Topology

theorem lower_exponent (k : ℕ) :
    ∀ b < ((k:ℝ)+2)/2, ∀ᶠ e : ℝ in 𝓝[>] 0,
      0 < worst (k+1) e ∧ b*log e⁻¹ ≤ log (worst (k+1) e) := by
  simpa using Triple.trace_growth (worst (k+1)) (k+2) (2*(k+1)) (by omega) (family k)

theorem four_lower : ∀ b < (2:ℝ), ∀ᶠ e : ℝ in 𝓝[>] 0,
    0 < worst 3 e ∧ b*log e⁻¹ ≤ log (worst 3 e) := by
  convert lower_exponent 2 using 1; norm_num

#print axioms lower_exponent
#print axioms four_lower
end ObjectiveTransport.Simplex
