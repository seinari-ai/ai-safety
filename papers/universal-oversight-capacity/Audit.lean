import Capacity

/-! After `lake build`, run `lake env lean --trust=0 Audit.lean`.
Selects every declaration attributed to `Capacity` project modules, including
generated declarations and private theorem names, verifies disk-to-import module
coverage, scans forbidden proof markers, and checks collective axiom dependencies. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Array String := #[]
  for n in env.header.moduleNames do
    if (`Capacity).isPrefixOf n then
      modules := modules.push (n.toString.replace "." "/" ++ ".lean")
  let mut sources := #["Capacity.lean"]
  for path in ← System.FilePath.walkDir "Capacity" do
    if path.extension == some "lean" then sources := sources.push path.toString
  unless sources.size == modules.size && sources.all modules.contains do
    throwError "sources and imports differ: {sources} / {modules}"
  for file in sources.push "Audit.lean" do
    let text ← IO.FS.readFile file
    for tok in #["sor" ++ "ry", "ad" ++ "mit", "native" ++ "_decide"] do
      if text.contains tok then throwError "{file}: forbidden marker {tok}"
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut declared : Nat := 0
  let mut used : NameSet := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`Capacity).isPrefixOf env.header.moduleNames[idx.toNat]! then
        total := total + 1
        for a in (← collectAxioms n) do used := used.insert a
        match ci with
        | .axiomInfo _ => declared := declared + 1; logError m!"project axiom: {n}"
        | .thmInfo _ => thms := thms + 1
        | _ => pure ()
  logInfo m!"modules: {modules.size}; declarations: {total}; theorems including generated: {thms}; project axioms: {declared}; 0 forbidden markers; transitive dependencies: {used.toList}"
  if thms = 0 then throwError "Missing theorem imports"
  if declared > 0 then throwError "Project axioms found"
  for a in used.toList do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected dependency: {a}"

-- Explicit axiom summaries for headline exported theorems.
#print axioms Capacity.ConcreteOversightGame.universal_oversight_capacity
#print axioms Capacity.portfolio_alternative
#print axioms Capacity.Market.sandwich
#print axioms Capacity.Market.exact_disclosed
#print axioms Capacity.Market.exact_adaptive
#print axioms Capacity.Market.screen_cut
#print axioms Capacity.Market.exact_screen
#print axioms Capacity.Dispatch.dispatch_value
#print axioms Capacity.Market.quota_frontier
#print axioms Capacity.Calendar.exact_irregular
#print axioms Capacity.Calendar.sharp
#print axioms Capacity.Calendar.power_law
#print axioms Capacity.Calendar.endpoint
#print axioms Capacity.Recall.all_finite
#print axioms Capacity.Recall.exact_clockless
#print axioms Capacity.Recall.exact_reader
