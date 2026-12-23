import Reflection
import Seinari.Audit
import Lean

/-! Run from the package root after `lake build`: `lake env lean --trust=0 Audit.lean`.
Audits every module under `Reflection` via `Seinari.auditProject`, cross-checks
that every `.lean` source file under `Reflection/` is imported, rejects forbidden
tokens and custom axioms, and prints transitive axioms of headline theorems. -/
open Lean

#eval Seinari.auditProject `Reflection

run_cmd do
  let header := (← getEnv).header
  let mut used : NameSet := {}
  let mut files : Array String := #[]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless (`Reflection).isPrefixOf mod.module do continue
    files := files.push (mod.module.toString.replace "." "/" ++ ".lean")
    for info in data.constants do
      if info.isAxiom then throwError "{mod.module}: custom axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms info.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod.module}: {info.name} depends on {ax}"
        used := used.insert ax
  if theorems == 0 then throwError "empty proof library"
  for path in ← (System.FilePath.mk "Reflection").walkDir do
    if path.extension == some "lean" && !files.contains path.toString then
      throwError "source outside import closure: {path}"
  for path in files do
    let text ← IO.FS.readFile path
    let words := text.splitToList (fun c => !(c.isAlphanum || c == '_'))
    for token in #["sor" ++ "ry", "ad" ++ "mit", "native_" ++ "decide", "axi" ++ "om", "uns" ++ "afe", "implemented_" ++ "by", "ext" ++ "ern"] do
      if words.contains token then throwError "{path}: forbidden token {token}"
  logInfo m!"Reflection source check: {files.size} modules, {declarations} declarations, {theorems} theorems (generated included); 0 custom axioms, 0 forbidden tokens; transitive axioms: {used.toList}"

#print axioms Reflection.Calculus.license_iff
#print axioms Reflection.Delegation.preservation
#print axioms Reflection.Delegation.Example.useful_and_override
#print axioms Reflection.Requests.exists_solution
#print axioms Reflection.Endpoint.law_not_machine
#print axioms Reflection.Market.feasible_iff
#print axioms Reflection.Market.reflective_boundary
#print axioms Reflection.Switch.Frontier.feedback_optimal
#print axioms Reflection.Switch.Frontier.strict_gap
#print axioms Reflection.Delegation.Bridge.sharp_iff
#print axioms Reflection.Delegation.Bridge.Example.constrained
#print axioms Reflection.Delegation.Bridge.Example.relaxed
#print axioms Reflection.Market.uniform_boundary
