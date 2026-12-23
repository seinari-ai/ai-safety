#!/usr/bin/env bash
# One-command reproduction:
#   1. Lean 4.33.0 (--trust=0) build of Seinari, required ConvexReports modules, and ScalarDesign.
#   2. Axiom and soundness audit (Seinari.auditProject + #print axioms checks).
#   3. C++20/GMP exact solver/verifier build, CLI smoke test, and 17,678-check benchmark replay.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

LEAN_THREADS="${LEAN_THREADS:-2}"
export LEAN_NUM_THREADS="$LEAN_THREADS"

echo "=== [1/4] Lean 4.33.0 (--trust=0) build (threads=${LEAN_THREADS}) ==="
lean --version
if [ ! -d ".lake/packages/mathlib" ]; then
  echo "Fetching pinned public Mathlib cache..."
  lake exe cache get
fi
lake build

echo "=== [2/4] Lean 4.33.0 (--trust=0) axiom & soundness audit ==="
lake env lean --trust=0 -DwarningAsError=true -j "$LEAN_THREADS" Audit.lean
lake env lean --trust=0 -j "$LEAN_THREADS" --stdin <<'EOF'
import ScalarDesign
#print axioms ScalarDesign.Center.iff_avoids
#print axioms ScalarDesign.Sign.reduction
#print axioms ScalarDesign.Center.small_reduction
#print axioms ScalarDesign.Pieces.Chart.extra
#print axioms ScalarDesign.Hinge.Design.calibrates
#print axioms ScalarDesign.Transfer.extract
#print axioms ScalarDesign.Transfer.full
#print axioms ScalarDesign.Transfer.crossing
#print axioms ScalarDesign.Faces.scalar_iff
#print axioms ScalarDesign.Faces.planar
#print axioms ScalarDesign.Simplex.scalar_iff
#print axioms ScalarDesign.Simplex.planar
#print axioms ScalarDesign.Breaks.bits
#print axioms ScalarDesign.Peak.peak_iff
#print axioms ScalarDesign.Precision.bits
EOF

echo "=== [3/4] C++20/GMP exact solver & verifier build + CLI smoke test ==="
make -j2

TMPDIR_SMOKE="$(mktemp -d)"
trap 'rm -rf -- "$TMPDIR_SMOKE"' EXIT

cat > "$TMPDIR_SMOKE/chow.in" <<'EOF'
matrix 4 3
0 1 1
1 0 1
1 1 0
1/4 1/4 1/4
EOF
cat > "$TMPDIR_SMOKE/chow.q" <<'EOF'
2
4/5 1/10 1/10   0 0
4/5 1/10 1/10   1 0
EOF
./synth "$TMPDIR_SMOKE/chow.in" > "$TMPDIR_SMOKE/chow.cert"
grep -qx 'chow 1/4' "$TMPDIR_SMOKE/chow.cert"
./synth "$TMPDIR_SMOKE/chow.in" "$TMPDIR_SMOKE/chow.cert" "$TMPDIR_SMOKE/chow.q"

cat > "$TMPDIR_SMOKE/table.in" <<'EOF'
table 3 2 2
1 2 10
2 4 11
3 2 01
EOF
./synth "$TMPDIR_SMOKE/table.in" > "$TMPDIR_SMOKE/table.cert"
./synth "$TMPDIR_SMOKE/table.in" "$TMPDIR_SMOKE/table.cert"

echo "=== [4/4] Benchmark & 17,678-check exact replay (with CIFAR-10H) ==="
CIFAR_URL="https://raw.githubusercontent.com/jcpeterson/cifar-10h/389f22d9d300ec71a4c44735d46f550c94b957ab/data/cifar10h-counts.npy"
CIFAR_SHA256="9b36b4550349af56c79083356312eb4af856cc5fd3caf1f669d40b9d0bbb69ff"
if [ -n "${CIFAR10H_COUNTS:-}" ]; then
  COUNTS_PATH="$CIFAR10H_COUNTS"
else
  mkdir -p "$ROOT/data"
  COUNTS_PATH="$ROOT/data/cifar10h-counts.npy"
  if [ ! -f "$COUNTS_PATH" ]; then
    echo "Downloading CIFAR-10H vote counts from pinned public commit..."
    curl -fsSL "$CIFAR_URL" -o "$COUNTS_PATH"
  fi
fi
echo "${CIFAR_SHA256}  ${COUNTS_PATH}" | sha256sum -c -
./bench "$COUNTS_PATH"

echo "ALL CHECKS PASSED: Lean 4.33.0 (--trust=0) + axioms + C++20/GMP synthesis & 17,678 benchmark checks."
