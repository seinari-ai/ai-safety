#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"

echo "=== [1/3] Checking Lean source hygiene ==="
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b' Goodhart Goodhart.lean Audit.lean; then
  echo "ERROR: Forbidden proof shortcut found in Lean sources." >&2
  exit 1
fi
if grep -rnE '^\s*axiom\b' Goodhart Goodhart.lean Audit.lean Seinari; then
  echo "ERROR: Custom axiom declaration found in Lean sources." >&2
  exit 1
fi

echo "=== [2/3] Building Lean 4.33.0 project with --trust=0 ==="
if [ ! -d ".lake/packages/mathlib" ]; then
  lake exe cache get
fi
LEAN_NUM_THREADS=2 lake build

echo "=== [3/3] Running transitive axiom audit under --trust=0 ==="
LEAN_NUM_THREADS=2 lake env lean --trust=0 --threads=2 Audit.lean

echo "VERIFIED: rlhf-goodhart Lean 4.33.0 build and --trust=0 axiom audit passed."
