import TestingPolicyMixtures
import Seinari.Audit

-- Check every declaration originating in Pure modules (all 149 modules)
-- against standard Lean axioms only (propext, Classical.choice, Quot.sound).
run_elab Seinari.auditProject `Pure

#check @TransportGame.Pool.OneRow.minimax
#check @TransportGame.Pool.OneRow.capped
#check @TransportGame.Pool.OneRow.paired
#check @TransportGame.Pool.all_confidence_lower
#check @TransportGame.Pool.confident_lower

#print axioms TransportGame.Pool.OneRow.minimax
#print axioms TransportGame.Pool.OneRow.capped
#print axioms TransportGame.Pool.OneRow.paired
#print axioms TransportGame.Pool.all_confidence_lower
#print axioms TransportGame.Pool.confident_lower
