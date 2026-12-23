import LatentWitness
import Seinari.Audit

-- Check every declaration originating in LatentWitness (including private,
-- generated and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `LatentWitness

#print axioms LatentWitness.k_nonneg
#print axioms LatentWitness.endpoints
#print axioms LatentWitness.merge
#print axioms LatentWitness.bin_merge
#print axioms LatentWitness.tc_nonneg
#print axioms LatentWitness.soft_nonneg
#print axioms LatentWitness.witness_soft
#print axioms LatentWitness.budget
#print axioms LatentWitness.uniform
#print axioms LatentWitness.five_state
#print axioms LatentWitness.refute
