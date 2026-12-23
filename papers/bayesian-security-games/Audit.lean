import BSG.Solution
import Lean

/-!
# Project-wide axiom and import audit for `BSG`

Checks the complete import closure of `BSG.Solution` across every `BSG.*` module:
1. Upstream conjecture module `FormalConjectures.Arxiv.«2610.08796».BayesianSecurityGames` is not imported.
2. Zero custom axioms are declared in any `BSG.*` module.
3. Every declaration across all 44 `BSG.*` modules depends exclusively on standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
4. Prints the type and axiom dependencies of the main theorem and each stage of the pipeline.
-/

open Lean

def auditBSG : CoreM Unit := do
  let header := (← getEnv).header
  let mut used : NameSet := {}
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in header.modules, data in header.moduleData do
    if (mod.module.toString.splitOn "BayesianSecurityGames").length > 1 then
      throwError "Forbidden import of upstream conjecture module: {mod.module}"
    unless (`BSG).isPrefixOf mod.module do continue
    modules := modules + 1
    for info in data.constants do
      if info.isAxiom then
        throwError "{mod.module}: custom axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms info.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod.module}: {info.name} depends on non-standard axiom {ax}"
        used := used.insert ax
  if modules == 0 || theorems == 0 then
    throwError "BSG: empty project audit"
  logInfo m!"BSG: {modules} modules, {declarations} declarations, {theorems} theorems; axioms {used.toList}"

run_elab auditBSG

#check Arxiv.«2610.08796».exists_isPolyTime_bayesNash
#print axioms Arxiv.«2610.08796».exists_isPolyTime_bayesNash
#print axioms BSG.uniform_solver
#print axioms Groundwork.PolyT.bsg_machine
#print axioms BSG.exists_auction
#print axioms BSG.exists_learner
#print axioms BSG.exists_recovery
#print axioms BSG.profile_reduction
