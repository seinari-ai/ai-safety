#!/usr/bin/env bash
# End-to-end CPU verification:
#   1. Build Lean 4.33.0 proofs with --trust=0 and run the module-level axiom audit.
#   2. Replay exact rational minor/rank verification (verify.py) and full
#      confirmation/pilot audit and figure regeneration (check.py) from archived TSVs.
set -euo pipefail
cd "$(dirname "$0")"

echo "==> Lean toolchain"
lean --version

if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  echo "==> Fetching pinned public Mathlib cache for project imports"
  mapfile -t imports < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' UnlearningReal/*.lean | sort -u)
  lake exe cache get "${imports[@]}"
fi

echo "==> Building Lean libraries (--trust=0, 2 threads)"
LEAN_NUM_THREADS=2 lake build UnlearningReal Seinari

echo "==> Running Lean axiom audit (--trust=0)"
lake env lean --trust=0 -j 2 Audit.lean

echo "==> Running exact rational minor and rank verification (verify.py)"
python3 -B verify.py

echo "==> Running confirmation and pilot recount (check.py)"
python3 -B check.py
