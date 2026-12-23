#!/usr/bin/env bash
# Invoked by run.sh and retrain.sh from a new working directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
test -d weights && test ! -e results || exit 2
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 -B "$src/cliff.py" replay
python3 -B "$src/collect.py" labels
for part in compare analysis margin verify plots; do
  python3 -B "$src/$part.py"
done
printf 'Results: %s/results\nFigures: %s/figures\n' "$PWD" "$PWD"
