import WeakToStrong
import Seinari.Audit

-- Check every declaration originating in WeakToStrong modules (including
-- private, generated and auxiliary constants) against standard axioms only.
run_elab Seinari.auditProject `WeakToStrong

#print axioms WeakToStrong.Design.minimax
#print axioms WeakToStrong.Design.compact_iff
#print axioms WeakToStrong.Design.exact_error_radius_iff
#print axioms WeakToStrong.Design.collapse_iff
#print axioms WeakToStrong.Six.phase_law
#print axioms WeakToStrong.Six.no_hard_rule
#print axioms WeakToStrong.Bins.learn
#print axioms WeakToStrong.Bins.raw_iff
#print axioms WeakToStrong.Bins.release
#print axioms WeakToStrong.Bins.erosion
#print axioms WeakToStrong.Bins.envelope_law
#print axioms WeakToStrong.Actions.restricted
#print axioms WeakToStrong.Actions.closed_iff
#print axioms WeakToStrong.Six.readout_law
#print axioms WeakToStrong.Six.pure_law
#print axioms WeakToStrong.Actions.spike_gap
#print axioms WeakToStrong.Bins.audited_learn
