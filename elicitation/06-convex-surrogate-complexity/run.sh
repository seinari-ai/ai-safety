#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then lake exe cache get; fi
lake build Seinari ConvexReports
exec lake env lean --trust=0 06-convex-surrogate-complexity/Audit.lean
