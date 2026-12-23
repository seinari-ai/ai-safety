#!/usr/bin/env bash
# Reproducible verification for "One Verifier Forever".
# Builds the entire Capacity Lean 4.33.0 library under --trust=0 and runs the
# complete module-closure, forbidden-marker, and axiom audit.
set -euo pipefail

root=$(cd "$(dirname "$0")" && pwd)
cd "$root"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== [0/2] Fetching pinned Mathlib v4.33.0 cache for imported modules ==="
  mapfile -t imports < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Capacity/*.lean | sort -u)
  lake exe cache get "${imports[@]}"
fi

echo "=== [1/2] Building Capacity library (Lean 4.33.0, --trust=0) ==="
lake build Capacity

echo "=== [2/2] Running full module-closure and axiom audit (--trust=0) ==="
lake env lean --trust=0 --threads=2 Audit.lean

echo "ALL CHECKS PASSED."
