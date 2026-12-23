#!/usr/bin/env bash
# Reproducible verification for "When to Retry a Suspicious Action".
# Builds the entire Control Lean 4.33.0 library under --trust=0, runs the
# complete module/axiom/marker audit, and runs the exact rational game-solver
# benchmark (9 games verified independently against a rational simplex tableau).
set -euo pipefail

root=$(cd "$(dirname "$0")" && pwd)
cd "$root"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== [0/3] Fetching pinned Mathlib v4.33.0 cache ==="
  lake exe cache get
fi

echo "=== [1/3] Building Control library (Lean 4.33.0, --trust=0) ==="
lake build Control

echo "=== [2/3] Running full module-closure and axiom audit (--trust=0) ==="
lake env lean --trust=0 --threads=2 Audit.lean

echo "=== [3/3] Running exact rational solver vs. simplex verification (9 games) ==="
lake env lean --threads=2 --run Bench.lean

echo "ALL CHECKS PASSED."
