#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

echo "=== [1/11] Checking Lean source hygiene ==="
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b' EmpiricalGoodhart.lean Audit.lean; then
  echo "ERROR: Forbidden proof shortcut found in Lean sources." >&2
  exit 1
fi
if grep -rnE '^\s*axiom\b' EmpiricalGoodhart.lean Audit.lean Seinari; then
  echo "ERROR: Custom axiom declaration found in Lean sources." >&2
  exit 1
fi

echo "=== [2/11] Building Lean 4.33.0 formalization and auditing axioms (--trust=0) ==="
if [ ! -d ".lake/packages/mathlib" ]; then
  lake exe cache get
fi
LEAN_NUM_THREADS=2 lake build
LEAN_NUM_THREADS=2 lake env lean --trust=0 --threads=2 Audit.lean

export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1

echo "=== [3/11] Unit tests (tests.py) ==="
python3 tests.py

echo "=== [4/11] Round 1 primary analysis (analyze.py) ==="
python3 analyze.py

echo "=== [5/11] Round 1 lexical analysis (lexical.py) ==="
python3 lexical.py

echo "=== [6/11] Round 1 192-bit Arb certification (verify.py) ==="
python3 verify.py

echo "=== [7/11] Conditional FP32 sensitivity (precision.py) ==="
python3 precision.py

echo "=== [8/11] Round 1 figures (plot.py) ==="
python3 plot.py

echo "=== [9/11] Round 2 analysis, monotone-null simulations & bootstraps (analyze_r2.py) ==="
python3 analyze_r2.py

echo "=== [10/11] Round 2 192-bit Arb certification (verify_r2.py) ==="
python3 verify_r2.py

echo "=== [11/11] Round 2 figures (plot_r2.py) ==="
python3 plot_r2.py

echo "VERIFIED: Lean 4.33.0 (--trust=0) audit + all 9 CPU analyses, 833,571 192-bit Arb certificates, and figures passed."
