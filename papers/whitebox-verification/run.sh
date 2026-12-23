#!/usr/bin/env bash
# Reproduce the Lean 4.33.0 (--trust=0) build and axiom audit for
# "Sparse-Table Testing with Selector Overwrite: Adaptivity and Critical Precision".
set -euo pipefail

root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "Fetching pinned public Mathlib binary cache..."
  lake exe cache get
fi

echo "=== Lean toolchain ==="
lake env lean --version

echo "=== Building Seinari and WhiteBox (--trust=0, 2 threads/job) ==="
lake build

echo "=== Running project axiom and source audit (--trust=0) ==="
lake env lean --trust=0 -j2 Audit.lean

echo "PASS: WhiteBox built and audited cleanly under --trust=0."
