import Scheming
import Lean.Util.CollectAxioms

/-! Run from the package root. Match defining modules, including private and
generated helpers, and check coverage of the source directory in both directions. -/
open Lean System

run_elab do
  let header := (← getEnv).header
  let mut used : NameSet := {}
  let mut origins : NameSet := {}
  let mut names : NameSet := {}
  let mut distinct : Nat := 0
  let mut distinctThms : Nat := 0
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless (`Scheming).isPrefixOf mod.module do continue
    origins := origins.insert mod.module
    modules := modules + 1
    for info in data.constants do
      if info.isAxiom then throwError "{mod.module}: custom axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      if !names.contains info.name then
        names := names.insert info.name
        distinct := distinct + 1
        if info.isTheorem then distinctThms := distinctThms + 1
      for ax in ← collectAxioms info.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod.module}: {info.name} depends on {ax}"
        used := used.insert ax
  if theorems == 0 then throwError "empty project audit"
  let paths : Array FilePath := (#["Scheming.lean", "Audit.lean"] : Array FilePath) ++ (← FilePath.walkDir "Scheming")
  let mut sources : Nat := 0
  for file in paths do
    unless file.extension == some "lean" do continue
    let text ← IO.FS.readFile file
    for token in #["sor" ++ "ry", "ad" ++ "mit", "native_" ++ "decide"] do
      if text.contains token then throwError "{file}: forbidden token {token}"
    if file.toString == "Audit.lean" then continue
    let mod := (String.intercalate "." (file.withExtension "").components).toName
    unless origins.contains mod do throwError "missing import {mod}"
    sources := sources + 1
  unless sources == modules do throwError "{sources} sources, {modules} loaded modules"
  logInfo m!"Scheming: {modules} modules; {declarations} serialized entries ({theorems} theorems); {distinct} distinct constants ({distinctThms} theorems); 0 forbidden tokens, 0 custom axioms; dependencies {used.toList}"
