import CircuitAudit
import Seinari.Audit

/-! Full project axiom and source-integrity audit.
Run via `./run.sh` or `lake env lean --trust=0 -j2 Audit.lean` after `lake build`. -/
open Lean

run_elab do
  Seinari.auditProject `CircuitAudit
  let env ← getEnv
  let mut modules : NameSet := {}
  for mod in env.header.modules do
    if (`CircuitAudit).isPrefixOf mod.module then
      modules := modules.insert mod.module
  let banned := #[
    "sor" ++ "ry",
    "ad" ++ "mit",
    "native_" ++ "decide",
    "un" ++ "safe",
    "implemented_" ++ "by",
    "@[ex" ++ "tern"
  ]
  for path in #["CircuitAudit.lean", "Audit.lean", "Seinari/Audit.lean"] do
    let src ← IO.FS.readFile path
    for token in banned do
      if src.contains token then throwError "{path} contains banned token {token}"
  let mut files : Nat := 0
  let mut named : Nat := 0
  for e in ← System.FilePath.readDir "CircuitAudit" do
    if e.path.extension != some "lean" then continue
    let some stem := e.path.fileStem | throwError "source without a stem: {e.path}"
    let mod := Name.str `CircuitAudit stem
    unless modules.contains mod do throwError "uncovered source {e.path}"
    files := files + 1
    let src ← IO.FS.readFile e.path
    for line in src.splitOn "\n" do
      if line.startsWith "theorem " || line.startsWith "private theorem " ||
          line.startsWith "@[simp] theorem " then named := named + 1
    for token in banned do
      if src.contains token then throwError "{e.path} contains banned token {token}"
  unless files == modules.toList.length - 1 do
    throwError "source/module mismatch: {files} files vs {modules.toList.length - 1} submodules"
  logInfo m!"{files} proof modules; {named} source theorems; 0 proof holes, 0 native decisions, 0 FFI escapes, 0 custom axioms"

#print axioms CircuitAudit.Gated.whiteBox_dichotomy
#print axioms CircuitAudit.Gated.indistinguishable
#print axioms CircuitAudit.DefectFamily.cuts_iff
#print axioms CircuitAudit.DefectFamily.slack_synthesis
#print axioms CircuitAudit.minimax_unseen
#print axioms CircuitAudit.unseen_defects
#print axioms CircuitAudit.Network.Net.network_dichotomy
#print axioms CircuitAudit.Keys.adaptive
#print axioms CircuitAudit.Keys.fixed
#print axioms CircuitAudit.Network.Net.support_dominance
#print axioms CircuitAudit.Network.Net.trace_collapse
#print axioms CircuitAudit.Network.Net.reverse_disclosure
#print axioms CircuitAudit.Keys.epsilon_collapse
#print axioms CircuitAudit.Gated.two_paths
#print axioms CircuitAudit.Keys.score_oracle
#print axioms CircuitAudit.Keys.singleton_tight
#print axioms CircuitAudit.Dense.mixed
#print axioms CircuitAudit.Dense.forced_flat
#print axioms CircuitAudit.Dense.live_flat
#print axioms CircuitAudit.Dense.strict_flat
#print axioms CircuitAudit.Keys.bounded_words
#print axioms CircuitAudit.Keys.bounded_cross
#print axioms CircuitAudit.Dense.bounded_words
#print axioms CircuitAudit.Dense.box_flat
#print axioms CircuitAudit.Dense.word_bits
