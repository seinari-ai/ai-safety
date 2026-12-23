import Strategic
import Lean.Util.CollectAxioms

/-! Count declarations by their *defining module*, including private proofs
and generated helpers. Compare the imported modules to the project sources.
The independent source scan also covers this audit. -/
open Lean

run_elab do
  let header := (← getEnv).header
  let mut used : NameSet := {}
  let mut modules : Array String := #[]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut named : Nat := 0
  for mod in header.modules, data in header.moduleData do
    unless (`Strategic).isPrefixOf mod.module do continue
    modules := modules.push ((mod.module.toString.replace "." "/") ++ ".lean")
    for info in data.constants do
      if info.isAxiom then throwError "{mod.module}: custom axiom {info.name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
      for ax in ← collectAxioms info.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod.module}: {info.name} depends on {ax}"
        used := used.insert ax
  if theorems == 0 then throwError "empty audit"
  let mut sources := #["Strategic.lean"]
  for path in ← (System.FilePath.mk "Strategic").walkDir do
    if path.extension == some "lean" then sources := sources.push path.toString
  for file in modules do
    unless sources.contains file do throwError "no source for {file}"
  for file in sources do
    unless modules.contains file do throwError "unimported source: {file}"
  for file in sources.push "Audit.lean" do
    let src ← IO.FS.readFile file
    let tokens := src.splitToList (fun c => !(c.isAlphanum || c == '_'))
    for word in ["sor" ++ "ry", "ad" ++ "mit", "native_" ++ "decide", "sor" ++ "ryAx"] do
      if tokens.contains word then throwError "{file}: prohibited token {word}"
    for line in src.lines do
      if line.startsWith "theorem " || line.startsWith "private theorem " ||
          line.startsWith "lemma " || line.startsWith "private lemma " then named := named + 1
  logInfo m!"{modules.size} library modules; {declarations} declarations; {theorems} theorem constants; {named} named proofs; 0 forbidden tokens; 0 custom axioms; transitive axioms {used.toList}"
