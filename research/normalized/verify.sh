#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [ "$#" -ne 2 ]; then
    printf '%s\n' "Usage: $0 /absolute/path/to/mathlib /absolute/path/to/lean" >&2
    exit 2
fi
cd "$(dirname "$0")/.."
mathlib=$1
lean=$2
LEAN_PATH="$mathlib/.lake/build/lib/lean"
for package in "$mathlib"/.lake/packages/*; do
    if [ -d "$package/.lake/build/lib/lean" ]; then
        LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
    fi
done
export LEAN_PATH
"$lean" --version
"$lean" normalized/MarkovNormalizedAlgebra.lean
python3 -u normalized/verify_cutoff.py
python3 -u normalized/verify_large.py
python3 -u normalized/verify_first_ulc.py
python3 -u normalized/verify_resonance.py
python3 -u normalized/verify_normalized.py --max-d 45 --minor-n-max 12 --structured
