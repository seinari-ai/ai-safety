#!/usr/bin/env bash
# Standalone reproducible verification for "How Much Must an Honest Advocate Know About a Fallible Judge?"
# Builds all Lean 4.33.0 modules with --trust=0 and runs the full axiom/postulate audit.
set -euo pipefail

cd "$(dirname "$0")"

echo "=== Toolchain ==="
lean --version

echo "=== Source integrity scan ==="
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)([^[:alnum:]_]|$)' Debate.lean Debate/; then
  echo "ERROR: Forbidden proof hole or escape hatch detected in Lean sources." >&2
  exit 1
fi
echo "Source scan passed: zero sorry, admit, native_decide, unsafe, implemented_by, extern, or custom axiom."

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== Populating pinned public Mathlib cache ==="
  lake exe cache get
fi

echo "=== Building Debate library with --trust=0 ==="
lake build

echo "=== Running transitive axiom audit under --trust=0 ==="
lake env lean --trust=0 Audit.lean

echo "VERIFICATION PASSED."
