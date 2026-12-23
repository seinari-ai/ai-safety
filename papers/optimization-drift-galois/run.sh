#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [ ! -d ".lake/packages/mathlib" ]; then
  lake exe cache get
fi

lake build
lake env lean --trust=0 Audit.lean
