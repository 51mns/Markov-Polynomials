#!/bin/sh
set -eu
mathlib=$1
lean=$2
cd "$(dirname "$0")"
test "$(git -C "$mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
"$lean" --version | grep 'version 4.24.0'
shasum -a 256 -c PUBLIC-THEOREM-INPUTS.sha256
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out:${E1_MATHLIB_CACHE:-$mathlib/.lake/build/lib/lean}:$mathlib/.lake/build/lib/lean"
for dep in "$mathlib"/.lake/packages/*; do
  [ ! -d "$dep/.lake/build/lib/lean" ] || LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done
if [ -z "${E1_MATHLIB_CACHE:-}" ]; then
  modules=$(sed -n 's/^import \(Mathlib[^[:space:]]*\).*/\1/p' *.lean fixed-i1/*.lean fixed-e1/*.lean fixed-b1/*.lean | sort -u)
  python3 -B support/build_missing.py "$mathlib" "$lean" "$out" $modules
fi
for name in MarkovMiddleBounds WeightedBridge WeightedFourier FiniteTilt BlockCovariance EntropyTiltLimit EntropyTransfer BlockTorus BlockDecay WordFourier WordDecay EntropyPressure EntropyPressureBox EntropyComplexTube EntropyComplexLog EntropyComplexCauchy LogFourierBridge CubicRemainder CubicCovariance; do
  "$lean" --root=fixed-i1 -o "$out/$name.olean" "fixed-i1/$name.lean"
done
for name in ShearTransfer StripCompression CutoffCompression AlternatingBlock HeightFibers CohnProjection BlockWord ChristoffelBlocks FareyMechanical FareyTree EVWCohn EVWRecurrence; do
  "$lean" --root=fixed-b1 -o "$out/$name.olean" "fixed-b1/$name.lean"
done
for name in EntropyEVWBridge EntropyRealLimit EntropyRegroup EntropyWindowIndex EntropyRotation EntropyWindowCounts EntropyChristoffelCoding EntropyPressureCounts EntropyPressureCanonical EntropyFiniteSaddle EntropySaddlePolygon EntropyPathPolygon EntropyChristoffelSaddle EntropyComplexReset EntropyComplexEVW EntropyComplexRegroup EntropyComplexLimit EntropyComplexDerivativeLimit; do
  "$lean" --root=fixed-e1 -o "$out/$name.olean" "fixed-e1/$name.lean"
done
for name in SaddleComparison GaussianMoments GaussianLeading IntegratedContrast ConditionalI1 ContrastThreshold WordEVW QualPlanar QualThreshold SaddleMoment; do
  "$lean" --root=fixed-i1 -o "$out/$name.olean" "fixed-i1/$name.lean"
done
for name in EntropyCovarianceAllTilts EntropyLineCurvature EntropyJensen EntropyLimitConvex EntropyArgmin EntropySaddleLimit EntropyPolynomialMass EntropyCoefficientLimit EntropyStrictConcavity EntropyRealLineAnalytic EntropyCanonicalCoefficient EntropyJointDifferentiability EntropyJointPressure EntropyJointHessian EntropyDualHessian EntropyAnalyticLimit EntropyJointAnalyticPressure EntropyDualAnalytic EntropyFullTerminal EntropyCompactConcavity EntropyPublicCoordinates; do
  "$lean" -o "$out/$name.olean" "$name.lean" >"$out/$name.log" 2>&1 || { cat "$out/$name.log"; exit 1; }
  cat "$out/$name.log"
  ! grep -E 'sorryAx|warning:|error:' "$out/$name.log"
done
