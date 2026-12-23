import SharpRisk
import Seinari.Audit

-- Check every declaration originating in all six project modules (including
-- private, generated, and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `Recovery
run_elab Seinari.auditProject `FixedList
run_elab Seinari.auditProject `Causal
run_elab Seinari.auditProject `CausalRisk
run_elab Seinari.auditProject `SharpList
run_elab Seinari.auditProject `SharpRisk

#print axioms Recovery.Regime.full_diamond
#print axioms Recovery.Regime.rational_diamond
#print axioms Recovery.Regime.causal_value
#print axioms Recovery.Regime.causal_gap
#print axioms Recovery.Regime.exact_adaptive
#print axioms Recovery.Regime.price
#print axioms Recovery.Stationary.minimax
#print axioms Recovery.Stationary.seed_lower
#print axioms Recovery.Regime.unique_root
#print axioms Recovery.Regime.exact_fixed
#print axioms Recovery.Regime.haslam_fixed
#print axioms Recovery.Regime.haslam_policy
