import DetectingDifferentAgents
import Seinari.Audit

-- Check every declaration originating in Pure modules (including private,
-- generated and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `Pure

#print axioms Controlled.Machine.horizon
#print axioms Controlled.Machine.same_kernel
#print axioms Controlled.Machine.adaptive_iff
#print axioms Controlled.Machine.adaptive_horizon
#print axioms Controlled.Machine.first_conditional
#print axioms Controlled.Machine.design_iff
#print axioms Controlled.Sharp.optimal
#print axioms Controlled.Sharp.joint
#print axioms Controlled.Sharp.three
#print axioms Controlled.Sharp.Close.finite_cost
#print axioms Controlled.Sharp.Close.cost
#print axioms Controlled.Machine.Below.five_percent
#print axioms Controlled.Poles.finite
#print axioms Controlled.Poles.tightened
#print axioms Controlled.Poles.forward
#print axioms Controlled.Poles.reverse
#print axioms Controlled.State.optimal
#print axioms Controlled.State.joint
#print axioms Controlled.State.sharp_expected
#print axioms Controlled.State.observable_limit
#print axioms Controlled.Once.impossible
