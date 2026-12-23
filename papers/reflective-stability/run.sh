#!/usr/bin/env bash
# Reproduce and audit the Lean 4.33.0 (--trust=0) formalization for
# "Proof-Carrying Delegation and Sharp Terminal Loss under Noisy Comparisons".
# On a fresh machine without .lake/packages/mathlib, fetches pinned public
# Mathlib cache automatically from lake-manifest.json.
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

LEAN_JOBS="${LEAN_JOBS:-2}"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== Fetching pinned public Mathlib cache (v4.33.0) ==="
  mapfile -t mathlib_imports < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Reflection/*.lean | sort -u)
  lake exe cache get "${mathlib_imports[@]}"
fi

echo "=== Building Reflection and Seinari with --trust=0 (threads=${LEAN_JOBS}) ==="
LEAN_NUM_THREADS="${LEAN_JOBS}" lake build Reflection Seinari

echo "=== Running --trust=0 project and axiom audit ==="
lake env lean --trust=0 --threads="${LEAN_JOBS}" Audit.lean

echo "ALL CHECKS PASSED."
