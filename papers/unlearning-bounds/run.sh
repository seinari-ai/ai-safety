#!/usr/bin/env bash
# End-to-end verification:
#   1. Build Lean 4.33.0 proofs with --trust=0 and run the module-level axiom audit.
#   2. Replay the UCI Digits certified neural fine-tuning and hidden-checkpoint game.
set -euo pipefail
cd "$(dirname "$0")"

echo "==> Lean toolchain"
lean --version

if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  echo "==> Fetching pinned public Mathlib cache for project imports"
  mapfile -t imports < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Unlearning/*.lean | sort -u)
  lake exe cache get "${imports[@]}"
fi

echo "==> Building Lean libraries (--trust=0, 2 threads)"
LEAN_NUM_THREADS=2 lake build Unlearning Seinari

echo "==> Running Lean axiom audit (--trust=0)"
lake env lean --trust=0 -j 2 Audit.lean

echo "==> Running UCI Digits certified fine-tuning and imitation experiment"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B experiment.py
