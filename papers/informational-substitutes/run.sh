#!/usr/bin/env bash
# Reproduce the Lean 4.33.0 (--trust=0) verification and axiom audit for
# Informational Substitutes and Complements.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

if [ ! -d ".lake/packages" ]; then
  echo "=== [1/4] Fetching pinned public Mathlib cache (Lean 4.33.0) ==="
  lake exe cache get
else
  echo "=== [1/4] Using existing .lake/packages ==="
fi

echo "=== [2/4] Building Seinari and EconCSLib libraries with --trust=0 (2 threads) ==="
lake build -- -j2

echo "=== [3/4] Running full project axiom and declaration audit (--trust=0) ==="
lake env lean --trust=0 -j2 Audit.lean

echo "=== [4/4] Checking target Lean sources for proof holes or unsafe shortcuts ==="
if python3 - << 'PY'
import os, re, sys
pat = re.compile(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern)\b')
bad = []
checked = 0
for root, _, files in os.walk("EconCSLib"):
    for fn in sorted(files):
        if not fn.endswith(".lean"):
            continue
        path = os.path.join(root, fn)
        checked += 1
        with open(path) as f:
            text = f.read()
        # Check raw file for sorry/sorryAx anywhere (even in comments)
        for lineno, line in enumerate(text.splitlines(), 1):
            m_raw = re.search(r'\b(sorry|sorryAx)\b', line)
            if m_raw:
                bad.append(f"{path}:{lineno}: raw {m_raw.group(0)}: {line.strip()}")
        # Check non-comment code for all forbidden constructs
        no_block = re.sub(r'/-.*?-/', '', text, flags=re.S)
        for lineno, line in enumerate(no_block.splitlines(), 1):
            code = line.split('--', 1)[0]
            m = pat.search(code)
            if m:
                bad.append(f"{path}:{lineno}: {m.group(0)}: {code.strip()}")
if bad:
    print("FAIL: forbidden proof hole or unsafe construct found:", file=sys.stderr)
    for b in bad:
        print(" ", b, file=sys.stderr)
    sys.exit(1)
print(f"Static source audit: 0 forbidden constructs across all {checked} Lean files in EconCSLib/.")
PY
then
  echo "VERIFICATION PASSED: Lean 4.33.0 --trust=0 build, full axiom audit, and static check succeeded."
else
  exit 1
fi
