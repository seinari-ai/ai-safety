#!/usr/bin/env bash
# Verify all six papers' Lean 4.33.0 formalizations under --trust=0.
# Run `lake exe cache get` once at the repo root before running this script.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
cd "$root"

echo "=== [1/6] Building Lake libraries (Papers 03, 04, 05, 06) with --trust=0 ==="
lake build

echo "=== [2/6] Auditing Paper 06 (ConvexReports) ==="
lake env lean --trust=0 06-convex-surrogate-complexity/Audit.lean

echo "=== [3/6] Auditing Paper 04 (TargetReports) ==="
lake env lean --trust=0 04-convex-surrogate-targets/Audit.lean

echo "=== [4/6] Auditing Paper 05 (Approx + ConvexReports + TargetReports) ==="
lake env lean --trust=0 05-convex-surrogate-approx/Audit.lean

echo "=== [5/6] Auditing Paper 03 (Empirical: Margin + Quantitative) ==="
./03-convex-surrogate-empirical/check-lean.sh

echo "=== [6/6] Building & Auditing Paper 01 (Universal) and Paper 02 (EDim) ==="
./01-universal-elicitation/check
./02-elicitation-dimension/verify.sh "$root"

echo "ALL SIX LEAN 4 FORMALIZATIONS VERIFIED UNDER --trust=0."
