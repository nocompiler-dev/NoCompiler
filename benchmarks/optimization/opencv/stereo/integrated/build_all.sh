#!/usr/bin/env bash
# Reuses the parent OpenCV and second-round projection builds; no in-place replacement.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/../work}
src=${OPENCV_SOURCE:-$work/src}
export STEREO_WORK="$work" OPENCV_SOURCE="$src"
base="$work/aarch64/lib/libopencv_calib3d.so.412"
out="$work/integrated"
mkdir -p "$out"
"$here/compile.sh" aarch64
python3 "$here/build.py" "$work/aarch64" "$src" "$out/experimental" > "$out/build.txt"
for group in bt left right all schedules bm; do
  python3 "$here/relocate_patches.py" "$base" "$base" "$out/$group/libopencv_calib3d.so.412" "$out/windows-$group" "$group" > "$out/patch-$group.txt"
done
python3 "$here/relocate_patches.py" "$base" "$out/experimental/libopencv_calib3d.so.412" "$out/combined/libopencv_calib3d.so.412" "$out/windows-combined" all > "$out/patch-combined.txt"
python3 "$here/build.py" --padded "$work/aarch64" "$src" "$out/padded" > "$out/padded-build.log"
python3 "$here/relocate_patches.py" "$base" "$out/padded/libopencv_calib3d.so.412" "$out/padded-combined/libopencv_calib3d.so.412" "$out/windows-padded-combined" all > "$out/patch-padded-combined.txt"
python3 "$here/build.py" --audit-reference "$work/aarch64" "$src" "$out/audit-reference" > "$out/audit-reference-build.log"
python3 "$here/relocate_patches.py" "$base" "$out/experimental/libopencv_calib3d.so.412" "$out/experimental-schedules/libopencv_calib3d.so.412" "$out/windows-experimental-schedules" schedules > "$out/patch-experimental-schedules.txt"
python3 "$here/build.py" --padded --fused-unary "$work/aarch64" "$src" "$out/fused" > "$out/fused-build.log"
python3 "$here/build.py" --audit-reference --narrow-coverage "$work/aarch64" "$src" "$out/narrow-coverage" > "$out/narrow-coverage-build.log"
python3 "$here/build.py" --padded --fused-unary --fused-unconditional "$work/aarch64" "$src" "$out/fused-branchfree" > "$out/fused-branchfree-build.log"
