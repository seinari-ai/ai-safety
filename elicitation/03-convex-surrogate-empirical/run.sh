#!/usr/bin/env bash
# Fetch pinned upstream dataset labels (inputs.tsv) and recompute all tables,
# certificates, and figures on CPU from archived weights.
# Writes outputs to a fresh working directory (or an explicit path passed as $1).
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ $# -ge 1 ]]; then
  work="$1"
  mkdir -p "$work"
else
  work=$(mktemp -d "${TMPDIR:-/tmp}/cvx-replay-XXXXXXXX")
fi
echo "CPU replay: $work"
cd "$work"
ln -s "$src/weights" weights
exec "$src/evaluate.sh"
