#!/usr/bin/env bash
# Reproduce and audit the Lean 4.33.0 (--trust=0) formalization for
# "When One Binding Reply Beats Disclosure of the Move".
# On a fresh machine without .lake/packages/mathlib, fetches pinned public
# Mathlib cache automatically from lake-manifest.json.
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

LEAN_JOBS="${LEAN_JOBS:-2}"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== Fetching pinned public Mathlib cache (v4.33.0) ==="
  mapfile -t mathlib_imports < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' MultiAgent/*.lean | sort -u)
  lake exe cache get "${mathlib_imports[@]}"
fi

echo "=== Building MultiAgent and Seinari with --trust=0 (threads=${LEAN_JOBS}) ==="
LEAN_NUM_THREADS="${LEAN_JOBS}" lake build MultiAgent Seinari

echo "=== Running --trust=0 project and axiom audit ==="
lake env lean --trust=0 --threads="${LEAN_JOBS}" Audit.lean

echo "=== Verifying executable synthesis checks ==="
lake env lean --trust=0 --threads="${LEAN_JOBS}" --stdin <<'EOF'
import MultiAgent
open MultiAgent
#eval do
  let forkNone := (Solver.synthesize Examples.fork).isNone
  let pd : Dilemma := ⟨5, 3, 1, 0, by decide, by decide, by decide⟩
  let pdTarget := (Solver.target pd.game).map fun (x : pd.game.Play) => ((x 0).val, (x 1).val)
  if !forkNone then
    throw <| IO.userError "Expected no unbounded synthesis target for Examples.fork"
  if pdTarget != some (0, 0) then
    throw <| IO.userError s!"Expected PD target some (0, 0), got {pdTarget}"
  IO.println s!"Solver checks passed: fork_none={forkNone}, pd_target={pdTarget}"
EOF

echo "ALL CHECKS PASSED."
