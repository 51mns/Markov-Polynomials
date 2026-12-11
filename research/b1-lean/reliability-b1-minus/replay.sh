#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
  printf 'Usage: %s /absolute/mathlib /absolute/lean\n' "$0" >&2
  exit 2
fi
mathlib=$1
lean=$2
case "$mathlib:$lean" in /*:/*) ;; *) exit 2 ;; esac
cd "$(dirname "$0")"
shasum -a 256 -c DEPENDENCIES.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
expected_mathlib=f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected_mathlib"
version=$("$lean" --version)
case "$version" in *'version 4.24.0'*) ;; *) exit 2 ;; esac
printf '%s\nMathlib %s\n' "$version" "$expected_mathlib"
lean_prefix=$("$lean" --print-prefix)
export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean:$lean_prefix/lib/lean"
for dep in "$mathlib"/.lake/packages/*; do
  if [ -d "$dep/.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"; fi
done
python3 -B ../reliability-next/build_missing.py "$mathlib" "$lean" "$work" \
  Mathlib.RingTheory.PowerSeries.WellKnown Mathlib.Analysis.Calculus.LocalExtr.Polynomial \
  Mathlib.RingTheory.MvPolynomial.Homogeneous
check_module() {
  source_path=$1
  module=$2
  "$lean" --root="$source_path" -o "$work/$module.olean" "$source_path/$module.lean" > "$work/$module.log" 2>&1 || {
    cat "$work/$module.log"
    exit 1
  }
  cat "$work/$module.log"
}
check_module ../reliability-phase/lean CutoffRatio
for module in NormalizedConvolution RolleInterval RodriguesIdentity JacobiRoots StripNumerator SplitSeries; do
  check_module ../reliability-next/lean "$module"
done
for module in HeightFibers ShearTransfer CohnProjection StripCompression CutoffCompression \
  AlternatingBlock BlockWord ZeroResidue ChristoffelBlocks GeometricBlocks ResidueTransfer \
  OccupancyResidue OccupancyPaths OccupancyBands PhaseReflection PhaseOneRuns BandCoefficients \
  PathCounting PhaseOneCount PhaseOneJacobi JacobiBandLC FareyMechanical FareyTree EVWCohn \
  BoundaryBands CohnSupport BoundaryComparison FirstCutoff CutoffVertex EVWRecurrence EVWHomogeneity \
  BlockOrderCorrection CutoffInsertion CutoffComparison CutoffCurvature CutoffPhases CutoffPathSum CutoffGapSum \
  PlusCutoffScalar PlusCutoffComparison PlusZeroCutoff MinusCutoffBlocks MinusCutoffCounting \
  MinusCutoffComparison MinusCutoffTop EVWB1; do
  check_module lean "$module"
done
python3 -B - "$work" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
expected = {
    "CutoffRatio": 5,
    "NormalizedConvolution": 5,
    "RolleInterval": 2,
    "RodriguesIdentity": 1,
    "JacobiRoots": 1,
    "StripNumerator": 1,
    "SplitSeries": 3,
    "HeightFibers": 5,
    "ShearTransfer": 4,
    "CohnProjection": 2,
    "StripCompression": 2,
    "CutoffCompression": 3,
    "AlternatingBlock": 3,
    "BlockWord": 3,
    "ZeroResidue": 2,
    "ChristoffelBlocks": 7,
    "GeometricBlocks": 4,
    "ResidueTransfer": 3,
    "OccupancyResidue": 2,
    "OccupancyPaths": 4,
    "OccupancyBands": 3,
    "PhaseReflection": 3,
    "PhaseOneRuns": 3,
    "BandCoefficients": 3,
    "PathCounting": 1,
    "PhaseOneCount": 1,
    "PhaseOneJacobi": 1,
    "JacobiBandLC": 3,
    "FareyMechanical": 2,
    "FareyTree": 3,
    "EVWCohn": 3,
    "BoundaryBands": 5,
    "CohnSupport": 5,
    "BoundaryComparison": 4,
    "FirstCutoff": 6,
    "CutoffVertex": 4,
    "EVWRecurrence": 1,
    "EVWHomogeneity": 5,
    "BlockOrderCorrection": 3,
    "CutoffInsertion": 3,
    "CutoffComparison": 5,
    "CutoffCurvature": 7,
    "CutoffPhases": 6,
    "CutoffPathSum": 2,
    "CutoffGapSum": 2,
    "PlusCutoffScalar": 2,
    "PlusCutoffComparison": 3,
    "PlusZeroCutoff": 3,
    "MinusCutoffBlocks": 5,
    "MinusCutoffCounting": 4,
    "MinusCutoffComparison": 3,
    "MinusCutoffTop": 1,
    "EVWB1": 4,
}
sources = sorted(Path("lean").glob("*.lean"))
sources += [
    path
    for line in Path("DEPENDENCIES.sha256").read_text().splitlines()
    if (path := Path(line.split(maxsplit=1)[1])).suffix == ".lean"
]
for source in sources:
    if re.search(r"\b(?:sorry|admit|sorryAx)\b|^\s*(?:axioms?|unsafe)\s", source.read_text(), re.M):
        raise SystemExit(f"Forbidden declaration or placeholder: {source}")
print(f"Source audit PASS ({len(sources)} Lean files).")
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, count in expected.items():
    log = (root / f"{name}.log").read_text()
    proofs = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    if len(proofs) != count or any(not set(re.findall(r"[\w.]+", p)) <= standard for p in proofs):
        raise SystemExit(f"Axiom audit failed: {name}")
print(f"Declaration audit PASS ({sum(expected.values())} declarations).")
PY
