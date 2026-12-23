import Pure.UniversalPrior.Published
import Pure.UniversalPrior.WeakFinal
import Pure.UniversalPrior.JumpForecast
import Seinari.Audit

-- Check every declaration originating in Pure.UniversalPrior modules (including
-- private, generated, and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `Pure.UniversalPrior

#print axioms UniversalPrior.published
#print axioms UniversalPrior.question_one
#print axioms UniversalPrior.Weak.simultaneous
#print axioms UniversalPrior.Weak.sharp
#print axioms UniversalPrior.Weak.question_two
#print axioms UniversalPrior.Weak.joint_simultaneous
#print axioms UniversalPrior.Weak.joint_sharp
#print axioms UniversalPrior.Weak.joint_question_two
#print axioms UniversalPrior.Weighted.bernoulli_joint
#print axioms UniversalPrior.JumpRandom.forecasts
