#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== Fetching Mathlib v4.33.0 public cache ==="
  lake exe cache get \
    Mathlib.CategoryTheory.Sites.Sheaf \
    Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1 \
    Mathlib.CategoryTheory.Category.Preorder \
    Mathlib.Algebra.Group.Subgroup.Defs \
    Mathlib.Algebra.Group.Pi.Basic \
    Mathlib.SetTheory.Cardinal.Finite \
    Mathlib.Data.Fintype.Perm \
    Mathlib.Data.Fintype.Prod \
    Mathlib.GroupTheory.Perm.Basic
fi

echo "=== Building Grounding with --trust=0 (Lean 4.33.0, max 2 threads) ==="
LEAN_NUM_THREADS=2 lake build Grounding

echo "=== Auditing Grounding modules, source markers, and transitive axioms (--trust=0) ==="
lake env lean --trust=0 --threads=2 Audit.lean

echo "=== PASS: Grounding built and audited under --trust=0 ==="
