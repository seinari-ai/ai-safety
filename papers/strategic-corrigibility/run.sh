#!/usr/bin/env bash
# Reproduce and audit the Lean 4.33.0 formalization under --trust=0.
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "Fetching pinned public Mathlib cache..."
  lake exe cache get
fi

echo "Building Strategic library with --trust=0..."
LEAN_NUM_THREADS=2 lake build Strategic

echo "Auditing all modules, declarations, source coverage, and axioms under --trust=0..."
LEAN_NUM_THREADS=2 lake env lean --trust=0 Audit.lean
