#!/usr/bin/env bash
# Verify Paper 03 Lean 4 modules (Margin.lean, Quantitative.lean) under --trust=0.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
cd "$root"
lake build ConvexReports
for f in Margin.lean Quantitative.lean; do
  lake env lean --trust=0 "$here/$f"
done
