#!/usr/bin/env bash
# Standalone reproducible verification for "Weak-Verifier Oversight: When Can a Patient Attacker Force Collapse?"
# Builds all Lean 4.33.0 modules with --trust=0 and runs the full axiom/postulate audit.
set -euo pipefail

cd "$(dirname "$0")"

echo "=== Toolchain ==="
lean --version

echo "=== Source integrity scan ==="
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|native_decide|unsafe|implemented_by|extern|axiom)([^[:alnum:]_]|$)' Oversight.lean Oversight/; then
  echo "ERROR: Forbidden proof hole or escape hatch detected in Lean sources." >&2
  exit 1
fi
echo "Source scan passed: zero sorry, admit, native_decide, unsafe, implemented_by, extern, or custom axiom."

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "=== Populating pinned public Mathlib cache ==="
  lake exe cache get
fi

echo "=== Building Oversight library with --trust=0 ==="
lake build

echo "=== Running transitive axiom audit under --trust=0 ==="
lake env lean --trust=0 Audit.lean

echo "VERIFICATION PASSED."
