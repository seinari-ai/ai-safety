#!/usr/bin/env bash
# End-to-end verification for "Non-Convergence of Universal Lower Semicomputable
# Semimeasures on Martin-Loef and Weakly 2-Random Sequences"
# 1. Builds the Lean 4.33.0 formalization (113 modules) under --trust=0.
# 2. Runs Audit.lean under --trust=0 to verify zero custom axioms and zero proof holes.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

echo "=== [1/3] Checking toolchain ==="
lean --version
lake --version

if [ ! -d ".lake/packages" ]; then
  echo "=== Fetching pinned Mathlib cache ==="
  lake exe cache get
fi

echo "=== [2/3] Building Lean libraries (Seinari, Pure) under --trust=0 ==="
lake build

echo "=== [3/3] Running full module-of-origin and #print axioms audit under --trust=0 ==="
AUDIT_OUT="$(lake env lean --trust=0 -j "${LEAN_NUM_THREADS}" Audit.lean 2>&1)"
printf '%s\n' "$AUDIT_OUT"

if ! printf '%s\n' "$AUDIT_OUT" | grep -q "Pure.UniversalPrior: 113 modules"; then
  echo "ERROR: expected Pure.UniversalPrior audit summary line missing." >&2
  exit 1
fi
if printf '%s\n' "$AUDIT_OUT" | grep -E "sorryAx|custom axiom|error:" >/dev/null; then
  echo "ERROR: unexpected axiom or audit error detected." >&2
  exit 1
fi

echo "ALL CHECKS PASSED."
