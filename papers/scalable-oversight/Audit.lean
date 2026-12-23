import Oversight
import Lean

open Lean

/-- Check the complete import closure of `Oversight` by defining module, including
private, generated, and auxiliary declarations. Fails loudly on any custom axiom,
non-standard transitive axiom dependency, or empty audit. -/
def auditProject (root : Name) : CoreM Unit := do
  let header := (← getEnv).header
  let mut used : NameSet := {}
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless root.isPrefixOf mod.module do continue
    modules := modules + 1
    for info in data.constants do
      if info.isAxiom then throwError "{mod.module}: custom axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms info.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod.module}: {info.name} depends on {ax}"
        used := used.insert ax
  if theorems == 0 then throwError "{root}: empty project audit"
  logInfo m!"{root}: {modules} modules, {declarations} declarations, {theorems} theorems; axioms {used.toList}"

run_elab auditProject `Oversight
