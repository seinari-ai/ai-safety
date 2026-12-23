#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then lake exe cache get; fi
exec ./02-elicitation-dimension/verify.sh "$PWD"
