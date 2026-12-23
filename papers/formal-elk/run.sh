#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"

echo "=== Building ELK with --trust=0 (Lean 4.33.0, max 2 threads) ==="
LEAN_NUM_THREADS=2 lake build

echo "=== Auditing ELK declarations and transitive axioms (--trust=0) ==="
lake env lean --trust=0 --threads=2 Audit.lean

echo "=== Replaying ELK with stock leanchecker ==="
lake env leanchecker --verbose ELK

echo "=== PASS: ELK built, audited, and kernel-replayed under --trust=0 ==="
