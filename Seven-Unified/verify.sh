#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use lake env bash verify.sh or provide the mathlib search path}"
b="$(mktemp -d "$PWD/.check.XXXXXXXX")"
trap 'rm -rf "$b"' EXIT
export LEAN_PATH="$b:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$b/Seven"
lean --version
ms=(Imports Octants Triangles Bounds Tiling Pattern Overlap Matching Contact Singleton Grid Polar Strict Trace Arcs NoCross Cross FinalCases Opposite Axis Types Reduction Sphere Meridian Longitude Parity Det Link Rows General Safe Nonplanar Slice Corner Cut Centers Choose Strand Obstruction Compass Direction Poles Short Reach Bands Bar Spacing Index Base Bank Labels Charts)
args=()
for i in "${ms[@]}"
do
  args+=("Seven.$i")
  echo "Compiling Seven.$i"
  lean -DwarningAsError=true -o "$b/Seven/$i.olean" "Seven/$i.lean"
done
echo "Compiling Seven"
lean -DwarningAsError=true -o "$b/Seven.olean" Seven.lean
args+=("Seven")
extra=(Three Corners Circle Tilt Spin Slide Cap Assemble Finish Switch Criterion Example Freedom Surface Eight Review8 Rotations Timetable Stages Motion Complete MotionAudit Orbit OctaOrbit Moduli SameTurn Relative Unified)
for i in "${extra[@]}"; do
  args+=("Seven.$i")
  echo "Compiling Seven.$i"
  lean -DwarningAsError=true -o "$b/Seven/$i.olean" "Seven/$i.lean"
done
lean -DwarningAsError=true Audit.lean
echo "Replaying project declarations"
lean -DwarningAsError=true --run Replay.lean "${args[@]}"
echo "Verification completed"
