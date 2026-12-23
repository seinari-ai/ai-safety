import WhiteBox
import Seinari.Audit

/-! Full project axiom and source-integrity audit.
Run via `./run.sh` or `lake env lean --trust=0 -j2 Audit.lean` after `lake build`. -/
open Lean

run_elab do
  Seinari.auditProject `WhiteBox
  let env ← getEnv
  let mut modules : NameSet := {}
  for mod in env.header.modules do
    if (`WhiteBox).isPrefixOf mod.module then
      modules := modules.insert mod.module
  let banned := #[
    "sor" ++ "ry",
    "ad" ++ "mit",
    "native_" ++ "decide",
    "un" ++ "safe",
    "implemented_" ++ "by",
    "@[ex" ++ "tern"
  ]
  for path in #["WhiteBox.lean", "Audit.lean", "Seinari/Audit.lean"] do
    let src ← IO.FS.readFile path
    for token in banned do
      if src.contains token then throwError "{path} contains banned token {token}"
  let mut files : Nat := 0
  let mut named : Nat := 0
  for e in ← System.FilePath.readDir "WhiteBox" do
    if e.path.extension != some "lean" then continue
    let some stem := e.path.fileStem | throwError "source without a stem: {e.path}"
    let mod := Name.str `WhiteBox stem
    unless modules.contains mod do throwError "uncovered source {e.path}"
    files := files + 1
    let src ← IO.FS.readFile e.path
    for line in src.splitOn "\n" do
      if line.startsWith "theorem " || line.startsWith "private theorem " ||
          line.startsWith "@[simp] theorem " || line.startsWith "lemma " ||
          line.startsWith "private lemma " then named := named + 1
    for token in banned do
      if src.contains token then throwError "{e.path} contains banned token {token}"
  unless files == modules.toList.length - 1 do
    throwError "source/module mismatch: {files} files vs {modules.toList.length - 1} submodules"
  logInfo m!"{files} proof modules; {named} source proofs; 0 proof holes, 0 native decisions, 0 FFI escapes, 0 custom axioms"

#print axioms WhiteBox.Example.adaptivity_gap
#print axioms WhiteBox.Trial.fixed_lower
#print axioms WhiteBox.Example.full_margin
#print axioms WhiteBox.Robust.strip_bridge
#print axioms WhiteBox.Robust.critical_precision
#print axioms WhiteBox.Example.three_mask_success
#print axioms WhiteBox.Example.three_mask_failure
#print axioms WhiteBox.Example.sign_optimal
#print axioms WhiteBox.Example.finite_bracket
#print axioms WhiteBox.Robust.network_frontier
#print axioms WhiteBox.Robust.projective
#print axioms WhiteBox.Robust.traffic
#print axioms WhiteBox.Robust.synthesis
#print axioms WhiteBox.robust_decoding
#print axioms WhiteBox.normal_form
#print axioms WhiteBox.coalition
#print axioms WhiteBox.Trial.polytope_law
#print axioms WhiteBox.Trial.off_sae_seeds
#print axioms WhiteBox.Trial.sharp_sae_seeds
#print axioms WhiteBox.Trial.off_sae_mixed
#print axioms WhiteBox.Trial.sharp_sae_mixed
#print axioms WhiteBox.one_more
#print axioms WhiteBox.Trial.decides_upper
#print axioms WhiteBox.Example.separation
#print axioms WhiteBox.Example.finite_seed
#print axioms WhiteBox.Example.switch_price
#print axioms WhiteBox.Example.same_fits
