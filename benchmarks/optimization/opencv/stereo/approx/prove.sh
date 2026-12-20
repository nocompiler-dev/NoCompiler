#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
work=${STEREO_WORK:-$here/../work}
nc=${NOCOMPILER:-nocompiler}
export NOCOMPILER_LEAN_DIR="$root/lean"
export LEAN_PATH="$root/lean/.lake/build/lib/lean"
(cd "$root/lean" && lake build NoCompiler.ISA.AArch64.Rel.ApproxWitness NoCompiler.Rel.Approx.IntegerBounds Tests.Rel.A64ApproxVectorDivision)
for module in PathLanes SubpixelBounds ProjectionBounds; do
    (cd "$root/lean" && lake env lean "$here/$module.lean")
done
lib="$work/approx/aarch64/project.so"
proofs="$work/approx/proofs"
mkdir -p "$proofs"
args=()
for i in 0 4 8 12; do
    args+=(--fp-in "[x0+$i]:1296" --fp-in "[x1+$i]:10..2560" --fp-out "x2+$i")
done
"$nc" equiv prove "$lib:project4_div32" "$lib:project4_approx" --target aarch64 --fp32 --approx 0.0001 "${args[@]}" --timeout 300 --keep "$proofs/vector" > "$proofs/vector.json"
"$nc" equiv prove "$lib:coordinate_div32" "$lib:coordinate32" --target aarch64 --fp32 --approx 0.0001 --fp-in s0:1296 --fp-in s1:10..2560 --fp-out s0 --timeout 300 --keep "$proofs/scalar" > "$proofs/scalar.json"
