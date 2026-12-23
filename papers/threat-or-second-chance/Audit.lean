import Lean
import ThreatOrSecondChance

/- Invoke with `lake env lean --trust=0 Audit.lean`. Audits every declaration
originating in `ThreatOrSecondChance` modules (including private, generated, and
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
    if (`ThreatOrSecondChance).isPrefixOf mod then modules := modules + 1
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ThreatOrSecondChance).isPrefixOf mod do continue
    count := count + 1
    if info.isAxiom then throwError "custom axiom {name}"
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{mod}: {name} depends on {ax}"
      unless found.contains ax do found := found.push ax
  if thms == 0 then throwError "no project theorems audited"
  logInfo m!"ThreatOrSecondChance: {modules} modules, {count} declarations, {thms} theorem declarations; dependencies: {found}"

#print axioms ThreatOrSecondChance.diagonal_non_identifiable
#print axioms ThreatOrSecondChance.manski_sharp_bounds
#print axioms ThreatOrSecondChance.monotone_ever_event_iff
#print axioms ThreatOrSecondChance.monotone_delta_bounds
#print axioms ThreatOrSecondChance.gemini_31_pro_bounds
#print axioms ThreatOrSecondChance.Joint3.synergy_bounds
#print axioms ThreatOrSecondChance.Joint3.lowerWitness_spec
#print axioms ThreatOrSecondChance.Joint3.upperWitness_spec
#print axioms ThreatOrSecondChance.rounding_sensitivity
#print axioms ThreatOrSecondChance.rate_04_infeasible_at_875
#print axioms ThreatOrSecondChance.factorial_decomposition
#print axioms ThreatOrSecondChance.anticipation_substitution_paradox
#print axioms ThreatOrSecondChance.root_only_odds_unidentifiable
#print axioms ThreatOrSecondChance.suffix_recovery_unique
