import Lean
import Grounding

/- Run in the package root after `lake build`. Module provenance includes private
and auxiliary declarations. Source checks also cover tactics that leave no trace. -/
open Lean

run_elab do
  let root := `Grounding
  let header := (← getEnv).header
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut used : NameSet := {}
  let mut modules : Array String := #[]
  let mut n : Nat := 0
  let mut t : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless root.isPrefixOf mod.module do continue
    modules := modules.push (mod.module.toString.replace "." "/" ++ ".lean")
    for info in data.constants do
      n := n + 1
      if info.isAxiom then throwError "{mod.module}: postulate {info.name}"
      if info.isTheorem then t := t + 1
      for dep in ← collectAxioms info.name do
        unless allowed.contains dep do throwError "{mod.module}: {info.name} uses {dep}"
        used := used.insert dep
  if t == 0 then throwError "empty audit"
  let mut files := #["Grounding.lean"]
  for path in ← System.FilePath.walkDir "Grounding" do
    if path.extension == some "lean" then files := files.push path.toString
  unless modules.size == files.size && files.all modules.contains do
    throwError "source and import sets differ: {files} / {modules}"
  let mut stated : Nat := 0
  for file in files do
    let src ← IO.FS.readFile file
    for marker in #["sor" ++ "ry", "ad" ++ "mit", "native" ++ "_decide"] do
      if src.contains marker then throwError "{file}: forbidden marker {marker}"
    for line in src.splitOn "\n" do
      if line.startsWith "theorem " then stated := stated + 1
  logInfo m!"Grounding: {modules.size} modules, {n} declarations, {t} theorem declarations ({stated} theorem statements in source); dependencies: {used.toList}; 0 custom postulates, 0 forbidden markers"
