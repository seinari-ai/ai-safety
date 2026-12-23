#!/usr/bin/env bash
# Build and verify all Lean 4.33.0 proofs under --trust=0 and run the transitive axiom audit.
set -euo pipefail

cd "$(dirname "$0")"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "Fetching pinned Mathlib4 cache..."
  lake exe cache get
fi

echo "=== Lean toolchain ==="
lake env lean --version

echo "=== Building Seinari and SmoothRates (with --trust=0) ==="
lake build

echo "=== Running transitive --trust=0 axiom audit ==="
lake env lean --trust=0 Audit.lean

echo "VERIFIED: SmoothRates and imported ConvexReports passed --trust=0 build and axiom audit."
