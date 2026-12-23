#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"

echo "=== Toolchain ==="
lean --version

echo "=== Source sanity scan ==="
if grep -nE '\b(sorry|admit|native_decide|unsafe|implemented_by)\b|@\[extern' \
  Statement.lean Proof.lean Geometry.lean Countable.lean Continuum.lean Twist.lean Simplex.lean Grid.lean; then
  echo "ERROR: Forbidden proof construct found in Lean source." >&2
  exit 1
fi

if [[ ! -d ".lake/packages/mathlib" ]]; then
  echo "=== Fetching pinned Mathlib cache ==="
  lake exe cache get
fi

echo "=== Building all 8 local modules with --trust=0 ==="
lake build

echo "=== Auditing all declarations and axioms with --trust=0 ==="
lake env lean --trust=0 -j 2 Audit.lean

echo "ALL 8 LEAN 4 MODULES VERIFIED UNDER --trust=0."
