#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/work}
variant=${1:-patched}
[[ -f "$work/$variant/libopencv_calib3d.so.412" ]] || { echo "missing requested calib3d: $variant" >&2; exit 1; }
mkdir -p "$work/differential"
run() {
    local kind=$1 scene=$2 pad=$3
    shift 3
    local lib="$work/aarch64/lib"
    local base="$lib/libopencv_calib3d.so.412" expected="$lib/libopencv_calib3d.so.412"
    local -a check=(python3 "$here/loaded_calib3d.py")
    if [ "$kind" != baseline ]; then expected="$work/$kind/libopencv_calib3d.so.412"; lib="$work/$kind:$lib"; check+=(--baseline "$base"); fi
    check+=(--expected "$expected" --)
    local -a runner=(qemu-aarch64-static -L "${SYSROOT:?set AArch64 glibc sysroot}"
        -E "LD_LIBRARY_PATH=$lib" -E "STEREO_SCENE=$scene" -U STEREO_PAD)
    if [ "$pad" = 1 ]; then runner+=(-E STEREO_PAD=1); fi
    "${check[@]}" "${runner[@]}" "$work/aarch64/stereo-bench" "$@" "$work/differential/$kind"
}
compare() {
    local scene=$1 pad=$2
    shift 2
    run baseline "$scene" "$pad" "$@"
    run "$variant" "$scene" "$pad" "$@"
    cmp "$work/differential/baseline.disp" "$work/differential/$variant.disp"
    cmp "$work/differential/baseline.xyz" "$work/differential/$variant.xyz"
}
if [ "$variant" = bm ]; then
    for cap in 1 31 63; do
        for block in 5 21 23; do
            export STEREO_BM_CAP="$cap" STEREO_BM_BLOCK="$block"
            for scene in noise stripes; do
                compare "$scene" 1 385 97 64 4 1 1 1 912
            done
        done
    done
    echo "18 BM input configurations matched byte for byte."
    exit 0
fi
if [ "$variant" = mutant ]; then
    run baseline shift 0 384 96 64 2 1 1 1 123
    run mutant shift 0 384 96 64 2 1 1 1 123
    if cmp -s "$work/differential/baseline.disp" "$work/differential/mutant.disp"; then
        echo "Mutant survived"
        exit 1
    fi
    echo "Mutant detected."
    exit 0
fi
for mode in 0 2 1 3; do
    for channels in 1 3; do
        for d in 64 128 256; do
            compare shift 0 384 96 "$d" "$mode" 1 1 "$channels" 167
        done
    done
done
for scene in constant noise stripes; do
    for mode in 0 2; do
        for d in 64 128 256; do
            compare "$scene" 1 385 97 "$d" "$mode" 1 1 1 912
        done
    done
done
echo "42 input configurations matched byte for byte."
