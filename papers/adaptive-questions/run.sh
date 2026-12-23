#!/usr/bin/env bash
# End-to-end verification for "Can Adapting the Second Question Reduce
# Worst-Case Error When Telling Two Causal Models Apart?"
# 1. Builds the Lean 4.33.0 formalization under --trust=0 (enforced in lakefile.toml).
# 2. Runs Audit.lean under --trust=0 to verify zero custom axioms and zero proof holes.
# 3. Verifies all exact rational values, quartic root bounds, and finite tree enumerations.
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

echo "=== [2/4] Building Lean libraries under --trust=0 ==="
lake build

echo "=== [3/4] Running full module-of-origin and #print axioms audit under --trust=0 ==="
AUDIT_OUT="$(lake env lean --trust=0 -j "${LEAN_NUM_THREADS}" Audit.lean 2>&1)"
printf '%s\n' "$AUDIT_OUT"

for mod in Recovery FixedList Causal CausalRisk SharpList SharpRisk; do
  if ! printf '%s\n' "$AUDIT_OUT" | grep -q "^${mod}: 1 modules"; then
    echo "ERROR: expected ${mod} audit summary line missing." >&2
    exit 1
  fi
done
if printf '%s\n' "$AUDIT_OUT" | grep -E "sorryAx|custom axiom|error:" >/dev/null; then
  echo "ERROR: unexpected axiom or audit error detected." >&2
  exit 1
fi

echo "=== [4/4] Verifying exact rational calculations and 5,488-tree enumeration ==="
python3 verify_numbers.py

echo "ALL CHECKS PASSED."
