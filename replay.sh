#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
  printf '%s\n' 'Usage: ./replay.sh /absolute/mathlib /absolute/lean [core|extended]' >&2
  exit 2
fi
mathlib=$1
lean=$2
mode=${3:-core}
case "$mode" in core|extended) ;; *) exit 2 ;; esac
case "$mathlib:$lean" in /*:/*) ;; *) printf '%s\n' 'Use absolute toolchain paths.' >&2; exit 2 ;; esac
cd "$(dirname "$0")"
python3 -B tools/check_manifest.py
python3 --version
lean_version=$("$lean" --version)
case "$lean_version" in *'version 4.24.0'*) ;; *) printf '%s\n' 'Expected Lean 4.24.0' >&2; exit 2 ;; esac
if [ -d "$mathlib/.git" ] || [ -f "$mathlib/.git" ]; then
  actual=$(git -C "$mathlib" rev-parse HEAD)
  [ "$actual" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ] || exit 2
  printf 'Mathlib commit %s\n' "$actual"
else
  printf '%s\n' 'Mathlib git metadata unavailable. Use the documented pinned checkout.'
fi
for section in middle frontier jacobi; do
  printf '\n%s\n' "$section"
  "./research/$section/verify.sh" "$mathlib" "$lean"
done
if [ "$mode" = extended ]; then
  for section in spectral normalized parallel10; do
    printf '\n%s\n' "$section"
    "./research/$section/verify.sh" "$mathlib" "$lean"
  done
fi
printf '\nReplay %s PASS\n' "$mode"
