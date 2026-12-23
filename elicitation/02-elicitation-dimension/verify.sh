#!/usr/bin/env bash
# Usage: ./verify.sh [/path/to/built/lean-4.33-mathlib-workspace]
# Defaults to the repository root (..) after `lake exe cache get`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
workspace=$(cd "${1:-$here/..}" && pwd)
lean=$(cd "$workspace" && elan which lean)
lib=$(cd "$workspace" && lake env printenv LEAN_PATH)
"$lean" --version
out=$(mktemp -d "${TMPDIR:-/tmp}/elicitation.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
cp "$here"/*.lean "$out/"
cd "$out"
export LEAN_PATH="$out:$lib"
export LEAN="$lean"

# Import source, never upstream build products. This release uses Lean 4.33.
rev=f9dc162170e8711f78059a87edcd38ffc44a1bfb
git init --quiet --bare upstream
git -C upstream fetch --quiet --depth=1 https://github.com/math-xmum/Brouwer "$rev"
mkdir Gametheory
for file in Gametheory/{PathComponents,Scarf,ScarfPath,Brouwer}.lean; do
  git -C upstream show "$rev:$file" > "$file"
done

# Both independent proof chains are built from source. Import declarations
# supply the dependencies so no second list of our modules is necessary.
{
  printf '%%.olean: %%.lean\n\t"$(LEAN)" --trust=0 -j4 -o $@ $<\n'
  for f in *.lean Gametheory/*.lean; do
    printf '%s.olean:' "${f%.lean}"
    while read -r keyword name _; do
      if [[ $keyword == import && -f ${name//.//}.lean ]]; then
        printf ' %s.olean' "${name//.//}"
      fi
    done < "$f"
    printf '\n'
  done
} > Makefile
make -k -j3 Audit.olean
