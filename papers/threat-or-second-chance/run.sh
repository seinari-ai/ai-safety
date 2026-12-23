#!/usr/bin/env bash
# Verification for "Threat or Second Chance? What AM-Bench’s Threat Contrast Identifies".
# 1. Builds the standalone Lean 4.33.0 formalization under --trust=0.
# 2. Runs Audit.lean under --trust=0 to verify zero custom axioms and zero sorry.
# 3. Kernel-replays all modules with stock leanchecker.
# 4. Verifies all 70 matched pairs in pairs.csv and all exact rational calculations.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

echo "=== [1/4] Building ThreatOrSecondChance under --trust=0 (Lean 4.33.0) ==="
lean --version
lake build

echo "=== [2/4] Auditing ThreatOrSecondChance declarations and axioms (--trust=0) ==="
AUDIT_OUT="$(lake env lean --trust=0 --threads="${LEAN_NUM_THREADS}" Audit.lean 2>&1)"
printf '%s\n' "$AUDIT_OUT"
if ! printf '%s\n' "$AUDIT_OUT" | grep -q "ThreatOrSecondChance:"; then
  echo "ERROR: missing ThreatOrSecondChance audit summary line." >&2
  exit 1
fi
if printf '%s\n' "$AUDIT_OUT" | grep -E "sorryAx|custom axiom|error:" >/dev/null; then
  echo "ERROR: unexpected axiom or audit error detected." >&2
  exit 1
fi

echo "=== [3/4] Kernel-replaying ThreatOrSecondChance with stock leanchecker ==="
lake env leanchecker --verbose ThreatOrSecondChance

echo "=== [4/4] Verifying 70 matched pairs and all exact rational bounds ==="
python3 verify_numbers.py

echo "ALL CHECKS PASSED."
