#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/../work}
arch=${1:-host}
mode=${2:-projection}
dest="$work/approx/$arch"
lib="$work/$arch/lib"
runner=()
if [ "$arch" = aarch64 ] && [ "${NATIVE_AARCH64:-0}" != 1 ]; then
    runner=(qemu-aarch64-static -L "${SYSROOT:?set SYSROOT}")
fi
run() {
    if [ "${#runner[@]}" -gt 0 ]; then
        "${runner[@]}" -E "LD_LIBRARY_PATH=$lib_path" "$@"
    else
        LD_LIBRARY_PATH="$lib_path" "$@"
    fi
}
lib_path=$lib
for d in ${DISPARITIES:-64 128 256}; do
    case "$mode" in
        projection)
            for scene in ${SCENES:-shift slant}; do
                run "$dest/bench" 2592 1944 "$d" 4 "${REPS:-2}" 123 "$scene"
            done ;;
        path) run "$dest/path" 2592 1944 "$d" ;;
        subpixel)
            for opt in 0 1; do
                lib_path="$dest/subpixel:$lib"
                NC_STEREO_SUBPIXEL_BUCKET=$opt STEREO_APPROX_DUMP="$dest/subpixel-$opt-$d" \
                    run "$dest/bench" 2592 1944 "$d" 4 "${REPS:-2}" 123 slant
            done
            python3 "$here/compare_disparity.py" "$dest/subpixel-0-$d.disp" "$dest/subpixel-1-$d.disp" >&2 ;;
        *) exit 2 ;;
    esac
done
