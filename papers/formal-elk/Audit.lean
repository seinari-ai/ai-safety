import Lean
import ELK

/- Invoke with `lake env lean Audit.lean`. Select by originating module, including
private, generated and auxiliary declarations regardless of their names. -/
open Lean

run_elab do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : Array Name := #[]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames do
    if (`ELK).isPrefixOf mod then modules := modules + 1
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ELK).isPrefixOf mod do continue
    count := count + 1
    if info.isAxiom then throwError "custom axiom {name}"
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{mod}: {name} depends on {ax}"
      unless found.contains ax do found := found.push ax
  if thms == 0 then throwError "no project theorems audited"
  logInfo m!"ELK: {modules} modules, {count} declarations, {thms} theorem declarations; dependencies: {found}"
