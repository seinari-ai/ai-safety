#!/usr/bin/env bash
# One-command reproduction: Lean 4.33.0 (--trust=0) build and full axiom audit.
set -euo pipefail

cd "$(dirname "$0")"

LEAN_THREADS="${LEAN_THREADS:-2}"

if [ ! -d .lake/packages/mathlib ]; then
  echo "=== Fetching pinned public Mathlib cache ==="
  lake exe cache get
fi

echo "=== Building Seinari and Frontier libraries (--trust=0) ==="
lake build

echo "=== Running full-closure axiom audit and #print axioms (--trust=0) ==="
lake env lean --trust=0 -j "${LEAN_THREADS}" Audit.lean

echo "VERIFIED: frontier-paper-audit Lean 4.33.0 build and axiom checks passed under --trust=0."
