#!/usr/bin/env bash
# End-to-end verification for "Finding the Coin: Finite-Width Zero-Diversity Dynamics
# and Positive-Diversity NTK Kernel SVM Bounds on the Coin Line"
# 1. Builds the Lean 4.33.0 formalization under --trust=0 (enforced in lakefile.toml).
# 2. Runs Audit.lean under --trust=0 to verify zero custom axioms and zero proof holes.
# 3. Verifies every exact rational interval bound and Gram certificate in the paper.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

echo "=== [1/4] Checking toolchain ==="
lean --version
lake --version

if [ ! -d ".lake/packages" ]; then
  echo "=== Fetching pinned Mathlib cache ==="
  lake exe cache get
fi

echo "=== [2/4] Building Lean libraries (Seinari, MAIS_O90) under --trust=0 ==="
lake build

echo "=== [3/4] Running full module-of-origin and #print axioms audit under --trust=0 ==="
AUDIT_OUT="$(lake env lean --trust=0 -j "${LEAN_NUM_THREADS}" Audit.lean 2>&1)"
printf '%s\n' "$AUDIT_OUT"

if ! printf '%s\n' "$AUDIT_OUT" | grep -q "MAIS_O90: 1 modules"; then
  echo "ERROR: expected MAIS_O90 audit summary line missing." >&2
  exit 1
fi
if printf '%s\n' "$AUDIT_OUT" | grep -E "sorryAx|custom axiom|ofReduceBool|error:" >/dev/null; then
  echo "ERROR: unexpected axiom or audit error detected." >&2
  exit 1
fi

echo "=== [4/4] Verifying exact rational interval certificates ==="
python3 verify_intervals.py

echo "ALL CHECKS PASSED."
