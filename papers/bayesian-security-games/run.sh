#!/usr/bin/env bash
# One-command --trust=0 build, upstream statement identity check, axiom audit,
# and kernel replay for BSG (Lean 4.35.0, matching pinned formal-conjectures).
#
# Usage:
#   ./run.sh                    # builds inside .lake/verify (git-ignored)
#   LEAN_THREADS=2 ./run.sh     # override Lean threads per job (default: 2)
#
# Prerequisites: git, bash, elan (with leanprover/lean4:v4.35.0), and network
# access on the first run to fetch pinned public dependencies and Mathlib cache.
set -euo pipefail

here=$(cd -- "$(dirname -- "$0")" && pwd)
work="$here/.lake/verify"
threads="${LEAN_THREADS:-2}"

fc_rev="3d02c2c4c126f5d28a9d70ca5cda6fddc3779894"
fm_rev="6bb031d7ecd6f25331359cd20e5d4333f389da9b"

mkdir -p "$work"

checkout() {
  local dest=$1 project=$2 rev=$3
  shift 3
  if [[ -d "$dest/.git" ]] && [[ "$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)" == "$rev" ]]; then
    return 0
  fi
  rm -rf "$dest"
  mkdir -p "$dest"
  git -C "$dest" init -q
  git -C "$dest" remote add origin "https://github.com/$project.git"
  git -C "$dest" fetch -q --depth 1 --filter=blob:none origin "$rev"
  git -C "$dest" sparse-checkout set --cone "$@"
  git -C "$dest" checkout -q --detach FETCH_HEAD
}

echo "=== [1/7] Fetching pinned public upstream sources ==="
checkout "$work/formal-conjectures" google-deepmind/formal-conjectures "$fc_rev" \
  FormalConjectures/Arxiv/2610.08796 FormalConjecturesForMathlib FormalConjecturesUtil
checkout "$work/formal-math" anthropics/formal-math "$fm_rev" \
  eth/proof/machines/StepMachines/Prog eth/proof/machines/ToTuring \
  eth/proof/networks/Groundwork/Net eth/proof/statements

# Apply ToTuring.patch idempotently and verify exact patch match.
if git -C "$work/formal-math" diff --quiet HEAD; then
  git -C "$work/formal-math" apply "$here/ToTuring.patch"
fi
git -C "$work/formal-math" diff HEAD | cmp - "$here/ToTuring.patch"

fc="$work/formal-conjectures"
up="../formal-math/eth/proof"

# Wire library sources inside the git-ignored .lake/verify workspace.
ln -sfn "$up/machines/ToTuring" "$fc/ToTuring"
ln -sfn "$up/machines/StepMachines" "$fc/StepMachines"
ln -sfn "$up/networks/Groundwork" "$fc/Groundwork"
for stmt in ThreeSatStatement NetworkStatements StepMachineStatements; do
  ln -sfn "$up/statements/${stmt}.lean" "$fc/${stmt}.lean"
done
ln -sfn "$here/BSG" "$fc/BSG"
ln -sfn "$here/Audit.lean" "$fc/Audit.lean"

# Ensure local library entries with --trust=0 and thread cap exist in the workspace lakefile.toml.
if ! grep -q 'name = "BSG"' "$fc/lakefile.toml"; then
  for lib in StepMachineStatements Groundwork StepMachines ToTuring BSG NetworkStatements ThreeSatStatement; do
    printf '\n[[lean_lib]]\nname = "%s"\nmoreLeanArgs = ["--trust=0", "-j%s"]\n' "$lib" "$threads" >> "$fc/lakefile.toml"
  done
fi

cd "$fc"

echo "=== [2/7] Checking toolchain and upstream revisions ==="
lean --version
printf 'formal-conjectures: %s\n' "$(git rev-parse HEAD)"
printf 'formal-math:        %s\n' "$(git -C ../formal-math rev-parse HEAD)"

echo "=== [3/7] Fetching Mathlib cache ==="
if [[ ! -d ".lake/packages/mathlib/.lake/build" ]]; then
  lake exe cache get
fi
printf 'mathlib:            %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"

echo "=== [4/7] Checking statement identity and source hygiene ==="
up_file=FormalConjectures/Arxiv/2610.08796/BayesianSecurityGames.lean
git diff --exit-code HEAD -- "$up_file" FormalConjecturesForMathlib/Computability
diff -u <(sed -n '/^namespace Arxiv/,/^end GameInput/p' "$up_file") \
        <(sed -n '/^namespace Arxiv/,/^end GameInput/p' BSG/Game.lean)
diff -u <(sed -n '/^@\[category research open/,/ := by$/p' "$up_file") \
        <(sed -n '/^@\[category research open/,/ := by$/p' BSG/Solution.lean)
echo "Game definitions, attributes, and theorem header match upstream byte-for-byte."

if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' "$here"/BSG/*.lean; then
  echo "ERROR: Forbidden keyword found in BSG sources." >&2
  exit 1
fi
echo "BSG source hygiene passed: 0 occurrences of sorry/admit/axiom/native_decide/unsafe/implemented_by/extern."

echo "=== [5/7] Building BSG.Solution with --trust=0 (threads/job=$threads) ==="
lake build BSG.Solution

echo "=== [6/7] Checking every BSG/*.lean file under --trust=0 (0 warnings) and running Audit.lean ==="
for f in BSG/*.lean; do
  out=$(lake env lean --trust=0 -j"$threads" "$f" 2>&1)
  if [[ -n "$out" ]]; then
    echo "ERROR: Unexpected output or warning in $f:" >&2
    printf '%s\n' "$out" >&2
    exit 1
  fi
done
echo "All 44 BSG/*.lean modules checked cleanly under --trust=0 with 0 warnings."

lake env lean --trust=0 -j"$threads" Audit.lean

echo "=== [7/7] Replaying all BSG modules through leanchecker ==="
lake env leanchecker --verbose BSG
echo "ALL CHECKS PASSED: BSG.Solution verified under --trust=0 and replayed through leanchecker."
