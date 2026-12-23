import RefutingCommonGoals
import Seinari.Audit

-- Check every declaration originating in Pure modules (all 93 modules)
-- against standard Lean axioms only (propext, Classical.choice, Quot.sound).
run_elab Seinari.auditProject `Pure

#check @ObjectiveTransport.Intervals.rejection
#check @ObjectiveTransport.Envelope.leading_constant
#check @ObjectiveTransport.Triple.sharp_exponent
#check @ObjectiveTransport.Triple.cpz
#check @ObjectiveTransport.Simplex.four_objectives

#print axioms ObjectiveTransport.Intervals.rejection
#print axioms ObjectiveTransport.Envelope.leading_constant
#print axioms ObjectiveTransport.Triple.sharp_exponent
#print axioms ObjectiveTransport.Triple.cpz
#print axioms ObjectiveTransport.Simplex.four_objectives
