import Grid
import Continuum
import Lean

open Lean

-- Walk every local constant, including private and generated declarations.
run_elab do
  let files := #[`Statement, `Proof, `Geometry, `Countable, `Continuum, `Twist, `Simplex, `Grid]
  let header := (← getEnv).header
  let mut used : NameSet := {}
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless files.contains mod.module do continue
    modules := modules + 1
    let src ← IO.FS.readFile (mod.module.toString ++ ".lean")
    for token in ["sorry", "admit", "native_decide"] do
      if src.contains token then throwError "{mod.module}: found forbidden token {token}"
    for info in data.constants do
      if info.isAxiom then throwError "{mod.module}: nonstandard axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms info.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod.module}: {info.name} depends on {ax}"
        used := used.insert ax
  unless modules == files.size do throwError "Incomplete audit: {modules}/{files.size} modules"
  logInfo m!"{modules} modules, {declarations} declarations, {theorems} theorems; axioms {used.toList}"

#check Elicitation.question_one
#check Elicitation.elicitable_iff_noCancellation
#check Elicitation.elicits_iff_separator
#check Elicitation.finite_laws
#check Elicitation.finite_rank
#check Elicitation.countable_laws
#check Elicitation.open_laws
#check Elicitation.open_simplex
#check Elicitation.Twist.affine_twist_iff
#check Elicitation.Twist.simplex_rigid
#check Elicitation.Twist.finite_vs_all
#check Elicitation.Twist.expected_loss_tie
#check Elicitation.Twist.grid_interior
#check Elicitation.Twist.grid_infinite
#check Elicitation.Twist.reverse_move
#check Elicitation.Twist.grid_dichotomy
#print axioms Elicitation.question_one
#print axioms Elicitation.finite_laws
#print axioms Elicitation.finite_rank
#print axioms Elicitation.countable_laws
#print axioms Elicitation.open_laws
#print axioms Elicitation.open_simplex
#print axioms Elicitation.Twist.expected_loss_tie
#print axioms Elicitation.Twist.affine_twist_iff
#print axioms Elicitation.Twist.finite_vs_all
#print axioms Elicitation.Twist.grid_dichotomy
