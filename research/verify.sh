#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
  printf '%s\n' "Usage: $0 /path/to/mathlib /path/to/lean" >&2
  exit 2
fi

cd "$(dirname "$0")"
mathlib=$1
lean=$2
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT HUP INT TERM

LEAN_PATH="$build_dir:$mathlib/.lake/build/lib/lean"
for package in "$mathlib"/.lake/packages/*; do
  if [ -d "$package/.lake/build/lib/lean" ]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
export LEAN_PATH

"$lean" --version
"$lean" MarkovFarey.lean
"$lean" -o "$build_dir/MarkovDiagonals.olean" MarkovDiagonals.lean
"$lean" MarkovFourthDiagonal.lean
python3 verify_markov.py
