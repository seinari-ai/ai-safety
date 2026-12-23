import MultiAgent
import Seinari.Audit
import Lean.Util.CollectAxioms

/-! `lake env lean --trust=0 Audit.lean` after `lake build`.
Audits every module under `MultiAgent` via `Seinari.auditProject` and
cross-checks that every `.lean` source file under `MultiAgent/` is imported,
contains no forbidden tokens, and depends only on standard Lean axioms. -/
open Lean

#eval Seinari.auditProject `MultiAgent

run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : NameSet := {}
  let mut used : NameSet := {}
  let mut total : Nat := 0
  let mut theorems : Nat := 0
  for mod in env.header.moduleNames do
    if (`MultiAgent).isPrefixOf mod then modules := modules.insert mod
  let mut files := #["MultiAgent.lean"]
  for file in ← System.FilePath.readDir "MultiAgent" do
    if file.path.extension == some "lean" then files := files.push file.path.toString
  for path in files do
    let mod := ((path.dropEnd 5).toString.replace "/" ".").toName
    unless modules.contains mod do throwError "unimported library source: {path}"
    let source ← IO.FS.readFile path
    let words := source.splitToList (fun c => !(c.isAlphanum || c == '_'))
    for tok in ["sorry", "admit", "native_decide", "axiom", "unsafe", "implemented_by", "extern"] do
      if words.contains tok then throwError "{path}: forbidden token {tok}"
  unless modules.toList.length == files.size do throwError "module/source count mismatch"
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[index.toNat]!
    unless modules.contains mod do continue
    total := total + 1
    if info.isAxiom then throwError "custom axiom {name} in {mod}"
    if info.isTheorem then theorems := theorems + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{mod}: {name} depends on {ax}"
      used := used.insert ax
  unless theorems != 0 && env.contains ``MultiAgent.master_iff do throwError "missing master theorem"
  logInfo m!"MultiAgent source check: {files.size} modules, {total} declarations, {theorems} theorem constants."
  logInfo m!"Transitive axioms: {used.toList}; custom axioms 0; sorry 0; admit 0; native_decide 0."

#print axioms MultiAgent.Inspection.implementation_iff
#print axioms MultiAgent.Inspection.economic_comparison
#print axioms MultiAgent.Inspection.ordinary_comparison
#print axioms MultiAgent.Inspection.deadline_iff
#print axioms MultiAgent.Inspection.two_roles
#print axioms MultiAgent.Crossing.reversal
#print axioms MultiAgent.Checksum.sharp
#print axioms MultiAgent.Checksum.last_mover
#print axioms MultiAgent.Controls.induced
#print axioms MultiAgent.master_iff
#print axioms MultiAgent.obstruction_iff
#print axioms MultiAgent.Solver.sound
