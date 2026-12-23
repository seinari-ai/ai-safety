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

echo "=== Escape-hatch scan ==="
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b' Sequential.lean Sequential/*.lean Audit.lean; then
  echo "ERROR: Forbidden proof escape hatch detected." >&2
  exit 1
fi

echo "=== Building Seinari and Sequential (with --trust=0 and -DwarningAsError=true) ==="
lake build

echo "=== Running transitive --trust=0 axiom audit ==="
lake env lean --trust=0 -DwarningAsError=true Audit.lean

echo "VERIFIED: Sequential and imported ConvexReports passed --trust=0 build and axiom audit."
