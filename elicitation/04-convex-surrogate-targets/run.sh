#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then lake exe cache get; fi
lake build Seinari TargetReports
exec lake env lean --trust=0 04-convex-surrogate-targets/Audit.lean
