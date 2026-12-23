#!/usr/bin/env bash
# End-to-end verification for "Exact State and Edit Costs of Protected Forgiveness
# in an Evolved Four-State Prisoner's Dilemma Controller".
# 1. Builds the standalone Lean 4.33.0 formalization under --trust=0.
# 2. Runs Audit.lean under --trust=0 to verify zero custom axioms and zero sorry.
# 3. Kernel-replays all modules with stock leanchecker.
# 4. Runs the exhaustive k = 1..64 finite-state verification script (check.mjs).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

echo "=== [1/4] Building TeachingForgiveness under --trust=0 (Lean 4.33.0) ==="
lean --version
lake build

echo "=== [2/4] Auditing TeachingForgiveness declarations and axioms (--trust=0) ==="
AUDIT_OUT="$(lake env lean --trust=0 --threads="${LEAN_NUM_THREADS}" Audit.lean 2>&1)"
printf '%s\n' "$AUDIT_OUT"
if ! printf '%s\n' "$AUDIT_OUT" | grep -q "TeachingForgiveness:"; then
  echo "ERROR: missing TeachingForgiveness audit summary line." >&2
  exit 1
fi
if printf '%s\n' "$AUDIT_OUT" | grep -E "sorryAx|custom axiom|error:" >/dev/null; then
  echo "ERROR: unexpected axiom or audit error detected." >&2
  exit 1
fi

echo "=== [3/4] Kernel-replaying TeachingForgiveness with stock leanchecker ==="
lake env leanchecker --verbose TeachingForgiveness

echo "=== [4/4] Running exhaustive k = 1..64 transition check (check.mjs) ==="
node check.mjs

echo "ALL CHECKS PASSED."
