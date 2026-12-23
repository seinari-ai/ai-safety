import HiddenMarkovPrediction
import Seinari.Audit

-- Check every declaration originating in Pure modules (including private,
-- generated and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `Pure

#print axioms UniversalPrior.Hidden.diffuse_iff_gap
#print axioms UniversalPrior.Hidden.gap_iff
#print axioms UniversalPrior.Hidden.joint_simultaneous
#print axioms UniversalPrior.Hidden.joint_iff
#print axioms UniversalPrior.Hidden.branch_iff_diffuse
#print axioms UniversalPrior.Hidden.countable_support_iff
#print axioms UniversalPrior.Hidden.branch_congr
#print axioms UniversalPrior.Hidden.predictive_iff
#print axioms UniversalPrior.Hidden.split_iff
#print axioms UniversalPrior.Hidden.branch_short
#print axioms UniversalPrior.Hidden.same_branch
#print axioms UniversalPrior.Hidden.Countdown.exact_length
#print axioms UniversalPrior.Hidden.Countdown.optimal
#print axioms UniversalPrior.Hidden.diffuse_initial
#print axioms UniversalPrior.Hidden.diffuse_step
#print axioms UniversalPrior.Hidden.diffuse_closed
#print axioms UniversalPrior.Hidden.diffuse_eq_hitting
#print axioms UniversalPrior.Hidden.hitBefore_tendsto
#print axioms UniversalPrior.Hidden.branch_computable
#print axioms UniversalPrior.Hidden.branch_class
#print axioms UniversalPrior.Hidden.diffuse_class
#print axioms UniversalPrior.Hidden.diffuse_level
#print axioms UniversalPrior.Hidden.diffuse_sharp
#print axioms UniversalPrior.Hidden.fast_family
#print axioms UniversalPrior.Hidden.finite_dyadic
