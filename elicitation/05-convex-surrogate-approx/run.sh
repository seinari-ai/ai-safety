#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then lake exe cache get; fi
lake build Seinari Approx
exec lake env lean --trust=0 05-convex-surrogate-approx/Audit.lean
