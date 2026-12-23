import SAE
import Seinari.Audit

run_elab Seinari.auditProject `SAE

open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut files : Array String := #[]
  for mod in header.modules do
    if (`SAE).isPrefixOf mod.module then
      files := files.push (mod.module.toString.replace "." "/" ++ ".lean")
  for path in ← (System.FilePath.mk "SAE").walkDir do
    if path.extension == some "lean" && !files.contains path.toString then
      throwError "source outside import closure: {path}"
  logInfo m!"SAE source closure verified: {files.size} modules"

#print axioms SAE.Graph.planted
#print axioms SAE.Graph.rotated
#print axioms SAE.Graph.matchedNegative
#print axioms SAE.Graph.minimum
#print axioms SAE.Graph.matchNear
#print axioms SAE.Graph.recovery
#print axioms SAE.Graph.extra
#print axioms SAE.Graph.extraExact
#print axioms SAE.Graph.budget
#print axioms SAE.Graph.countGood
#print axioms SAE.Graph.failure
#print axioms SAE.Graph.reuse
#print axioms SAE.Graph.lineResponse
#print axioms SAE.Plant.optimum
#print axioms SAE.Plant.exact_phase
#print axioms SAE.Plant.coexistence
#print axioms SAE.Plant.absorbing
#print axioms SAE.Fit.Absorbs.offRays
#print axioms SAE.Plant.top_one_phase
#print axioms SAE.L1.hierarchy
#print axioms SAE.Example.low
#print axioms SAE.Example.tie
#print axioms SAE.Example.high
#print axioms SAE.Example.explicit_absorber
#print axioms SAE.Example.fractions
#print axioms SAE.Example.scale_flip
