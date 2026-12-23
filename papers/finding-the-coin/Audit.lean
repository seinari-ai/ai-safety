import MAIS_O90
import Seinari.Audit

-- Check every declaration originating in MAIS_O90 (including private,
-- generated and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `MAIS_O90

#print axioms MAISO90.ntk_probe_contrib_nondecreasing
#print axioms MAISO90.ntk_positive_orthant_invariant
#print axioms MAISO90.ntk_residual_sum_diverges
#print axioms MAISO90.ntk_positive_orthant_prob
#print axioms MAISO90.dual_sign_criterion
#print axioms MAISO90.separator_margin_and_norm
#print axioms MAISO90.ray_second_deriv_positive
#print axioms MAISO90.ntk_endpoint_certificates
#print axioms MAISO90.svm_unseen_negative
#print axioms MAISO90.margin_optimizer_probe
