#!/bin/sh
set -eu
[ "$#" -eq 2 ] || { echo "usage: $0 /absolute/mathlib /absolute/lean"; exit 2; }
mathlib=$1
lean=$2
case "$mathlib:$lean" in /*:/*) ;; *) exit 2 ;; esac
cd "$(dirname "$0")"
test "$(git -C "$mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
version=$("$lean" --version)
case "$version" in *'version 4.24.0'*'797c613eb9b6d4ec95db23e3e00af9ac6657f24b'*) ;; *) exit 2 ;; esac
printf '%s\nMathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7\n' "$version"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
cache=${I1_MATHLIB_CACHE:-"$out"}
export LEAN_PATH="$out:$cache:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*; do
  [ ! -d "$dep/.lake/build/lib/lean" ] || LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
# Optional Mathlib-only prebuilt merged root. All project Lean modules are rebuilt.
if [ "${I1_PREBUILT_MATHLIB_ROOT:-}" != "$cache" ]; then
  modules=$(sed -n 's/^import \(Mathlib[^[:space:]]*\).*/\1/p' lean/*.lean b1/*.lean | sort -u)
  python3 -B support/build_missing.py "$mathlib" "$lean" "$out" $modules
fi
compile() {
  src=$1; shift
  for name in "$@"; do
    "$lean" --root="$src" -o "$out/$name.olean" "$src/$name.lean" > "$out/$name.log" 2>&1 ||
      { cat "$out/$name.log"; exit 1; }
    cat "$out/$name.log"
  done
}
compile lean FiniteTilt
compile lean BlockCovariance
compile lean EntropyTiltLimit
compile lean EntropyTransfer
compile lean EntropyPressure
compile lean EntropyPressureBox
compile lean EntropyComplexTube
compile lean ExplicitTubePrimitive
compile lean EntropyComplexLog
compile lean ExplicitLogTube
compile lean WeightedFourier
compile lean MarkovMiddleBounds
compile lean BlockTorus
compile lean BlockDecay
compile lean WeightedBridge
compile lean WordFourier
compile lean WordDecay
compile lean EntropyComplexCauchy
compile lean LogFourierBridge
compile lean CubicRemainder
compile lean ExplicitCauchy
compile lean CubicCovariance
compile lean QualPlanar
compile lean ExplicitStationary
compile lean SaddleComparison
compile lean GaussianMoments
compile lean GaussianLeading
compile lean IntegratedContrast
compile lean ConditionalI1
compile lean ContrastThreshold
compile lean QualThreshold
compile lean ExplicitThreshold
compile lean EntropyFiniteSaddle
compile lean SaddleMoment
compile b1 ShearTransfer
compile b1 StripCompression
compile b1 CutoffCompression
compile b1 AlternatingBlock
compile b1 HeightFibers
compile b1 CohnProjection
compile b1 BlockWord
compile b1 ChristoffelBlocks
compile b1 FareyMechanical
compile b1 FareyTree
compile b1 EVWCohn
compile b1 EVWRecurrence
compile lean WordEVW
compile lean UniformI1
compile lean ExplicitI1
compile lean EntropySaddlePolygon
compile lean EntropyPathPolygon
compile lean ExplicitBoundary
python3 -B - "$out" <<'PY'
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
needed = {"ExplicitTubePrimitive": 10, "ExplicitLogTube": 3, "ExplicitCauchy": 2,
          "ExplicitStationary": 3, "ExplicitThreshold": 4, "ExplicitI1": 2, "ExplicitBoundary": 4}
count = 0
for log in root.glob('*.log'):
    raw = log.read_text()
    if re.search(r"declaration uses .?sorry|sorryAx", raw):
        raise SystemExit(f"Unverified declaration in {log.name}")
    audit = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", raw)
    if any(not set(re.findall(r"[\w.]+", row)) <= allowed for row in audit):
        raise SystemExit(f"Unexpected axiom audit for {log.name}: {audit}")
    if log.stem in needed and len(audit) != needed.pop(log.stem):
        raise SystemExit(f"Unexpected audited count for {log.name}: {audit}")
    count += len(audit)
if needed:
    raise SystemExit(f"Missing project modules: {needed}")
print(f"I1 narrow publication replay PASS (28 new, {count-28} reused audited declarations).")
PY
