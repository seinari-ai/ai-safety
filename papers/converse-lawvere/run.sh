#!/usr/bin/env bash
# Reproduce the Lean 4.33.0 (--trust=0) build and axiom audit for ConverseLawvere.
# On a fresh machine with no local .lake/packages, this fetches pinned public Mathlib oleans.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "=== Fetching pinned Mathlib v4.33.0 cache ==="
  lake exe cache get
fi

echo "=== Building Seinari audit & ConverseLawvere libraries (--trust=0) ==="
lake build Seinari ConverseLawvere

echo "=== Running --trust=0 project-wide axiom audit ==="
lake env lean --trust=0 -j "${LEAN_NUM_THREADS}" Audit.lean

echo "CONVERSE_LAWVERE_VERIFIED: Lean 4.33.0 --trust=0 build and axiom audit passed."
