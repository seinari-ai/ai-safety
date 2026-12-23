import Lean
import TeachingForgiveness

/- Invoke with `lake env lean --trust=0 Audit.lean`. Audits every declaration
originating in `TeachingForgiveness` modules (including private, generated, and
auxiliary constants) against standard Lean axioms only. -/
open Lean

run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : Array Name := #[]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames do
    if (`TeachingForgiveness).isPrefixOf mod then modules := modules + 1
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`TeachingForgiveness).isPrefixOf mod do continue
    count := count + 1
    if info.isAxiom then throwError "custom axiom {name}"
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{mod}: {name} depends on {ax}"
      unless found.contains ax do found := found.push ax
  if thms == 0 then throwError "no project theorems audited"
  logInfo m!"TeachingForgiveness: {modules} modules, {count} declarations, {thms} theorem declarations; dependencies: {found}"

#print axioms TeachingForgiveness.cdcd_synchronizes
#print axioms TeachingForgiveness.no_shorter_sync_word
#print axioms TeachingForgiveness.zero_conserved_bits
#print axioms TeachingForgiveness.operational_quotient_readout
#print axioms TeachingForgiveness.operational_quotient_injective
#print axioms TeachingForgiveness.k1_fixed_graph_unique
#print axioms TeachingForgiveness.min_states_lower_bound
#print axioms TeachingForgiveness.minRepair_realizes
#print axioms TeachingForgiveness.exact_min_states
#print axioms TeachingForgiveness.mid_match_state2_obstruction
#print axioms TeachingForgiveness.zero_edits_impossible
#print axioms TeachingForgiveness.one_edit_capacity_lower_bound
#print axioms TeachingForgiveness.one_edit_exact_capacity
#print axioms TeachingForgiveness.minRepair_editCount
#print axioms TeachingForgiveness.k1_capacity4_requires_three_edits
#print axioms TeachingForgiveness.k1TwoEdit_correct
#print axioms TeachingForgiveness.k2_headline
