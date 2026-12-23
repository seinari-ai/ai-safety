import Lean
import Control

-- Check provenance, including private declarations and generated proofs.
-- Match the imported modules against every library source on disk.
open Lean

run_elab do
  let header := (← getEnv).header
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  let mut modules : Array String := #[]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless (`Control).isPrefixOf mod.module do continue
    modules := modules.push (mod.module.toString.replace "." "/" ++ ".lean")
    for info in data.constants do
      if info.isAxiom then throwError "{mod.module}: custom axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      for dep in ← collectAxioms info.name do
        unless allowed.contains dep do throwError "{mod.module}: {info.name} uses {dep}"
        used := used.insert dep
  if theorems == 0 then throwError "empty audit"
  let mut sources := #["Control.lean"]
  for path in ← System.FilePath.walkDir "Control" do
    if path.extension == some "lean" then sources := sources.push path.toString
  unless sources.size == modules.size && sources.all modules.contains do
    throwError "sources and imports differ: {sources} / {modules}"
  let mut stated : Nat := 0
  let mut lemmas : Nat := 0
  for file in sources.push "Audit.lean" do
    let text ← IO.FS.readFile file
    for line in text.splitOn "\n" do
      let decl := (line.dropPrefix "@[simp] ").dropPrefix "private "
      if decl.startsWith "theorem " then stated := stated + 1
      if decl.startsWith "lemma " then lemmas := lemmas + 1
    for tok in #["sor" ++ "ry", "ad" ++ "mit", "native" ++ "_decide"] do
      if text.contains tok then throwError "{file}: forbidden marker {tok}"
  logInfo m!"Control: {modules.size} modules, {declarations} declarations, {theorems} theorem constants including generated proofs; source: {stated} theorems + {lemmas} lemmas; 0 custom axioms, 0 forbidden markers; transitive axioms: {used.toList}"

-- Execute the same algorithm whose exact output is checked by the kernel in
-- Control.Example.exact_output. Expected: value, blue site-0 mass, red site-0 mass.
#eval Control.Example.output

-- Explicit axiom summaries for headline exported theorems.
#print axioms Control.Resample.Retry.robust_frontier
#print axioms Control.Resample.frontier
#print axioms Control.Resample.order
#print axioms Control.Resample.Retry.transfer
#print axioms Control.Resample.Retry.order_effect
#print axioms Control.Joint.extraction
#print axioms Control.Joint.extraction_weight
#print axioms Control.Joint.scalar_law
#print axioms Control.weak_verifier
#print axioms Control.finite_memory
#print axioms Control.fallible_debate
#print axioms Control.off_switch
#print axioms Control.deception_audit
#print axioms Control.Debate.behavior_value
