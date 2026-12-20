#!/usr/bin/env bash
# Run a native or emulated full-resolution matrix. Output contains CSV rows.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/work}
arch=${1:-host}
variant=${2:-baseline}
reps=${REPS:-3}
runner=()
lib="$work/$arch/lib"
if [ "$variant" != baseline ]; then
    lib="$work/$variant:$lib"
fi
if [ "$arch" = aarch64 ]; then
    if [ "${NATIVE_AARCH64:-0}" = 1 ]; then
        export LD_LIBRARY_PATH="$lib"
    else
        runner=(qemu-aarch64-static -L "${SYSROOT:?set SYSROOT to an AArch64 glibc sysroot}" -E "LD_LIBRARY_PATH=$lib")
    fi
else
    export LD_LIBRARY_PATH="$lib"
fi
mkdir -p "$work/results"
for mode in ${MODES:-0 2 4}; do
    for d in ${DISPARITIES:-64 128 256}; do
        for threads in ${THREADS:-1 4}; do
            prefix=-
            if [ "${DUMP:-0}" = 1 ]; then
                prefix="$work/results/$arch-$variant-$mode-$d-$threads"
            fi
            "${runner[@]}" "$work/$arch/stereo-bench" "${WIDTH:-2592}" "${HEIGHT:-1944}" "$d" "$mode" "$threads" "$reps" "${CHANNELS:-1}" "${SEED:-123}" "$prefix"
        done
    done
done
