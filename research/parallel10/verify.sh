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
"$lean" parallel10/MarkovCampaignAlgebra.lean
python3 --version
printf "\n%s\n" "parallel10/01_factorial/verify.py"
python3 -B -u "parallel10/01_factorial/verify.py"
printf "\n%s\n" "parallel10/01_factorial/verify_runs.py"
python3 -B -u "parallel10/01_factorial/verify_runs.py"
printf "\n%s\n" "parallel10/03_direct_verify.py"
python3 -B -u "parallel10/03_direct_verify.py"
printf "\n%s\n" "parallel10/04_channels_verify.py"
python3 -B -u "parallel10/04_channels_verify.py"
printf "\n%s\n" "parallel10/05_gaps_verify.py"
python3 -B -u "parallel10/05_gaps_verify.py"
printf "\n%s\n" "parallel10/06_cutoff_verify.py"
python3 -B -u "parallel10/06_cutoff_verify.py"
printf "\n%s\n" "parallel10/08_thin_probe.py"
python3 -B -u "parallel10/08_thin_probe.py"
printf "\n%s\n" "parallel10/09_exact_transfer.py"
python3 -B -u "parallel10/09_exact_transfer.py"
