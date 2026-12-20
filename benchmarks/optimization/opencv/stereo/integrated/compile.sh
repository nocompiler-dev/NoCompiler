#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/../work}
src=${OPENCV_SOURCE:-$work/src}
arch=${1:-aarch64}
mkdir -p "$work/integrated/$arch"
cc=(g++); flags=(-O3 -fno-fast-math -ffp-contract=off -std=c++17 -march=native)
if [[ $arch == aarch64 ]]; then
  cc=(zig c++ -target aarch64-linux-gnu.2.28 -mcpu=cortex_a76)
  flags=(-O3 -fno-fast-math -ffp-contract=off -std=c++17)
fi
includes=(-I"$work/$arch")
for mod in core imgproc calib3d features2d flann; do includes+=(-I"$src/modules/$mod/include"); done
"${cc[@]}" "${flags[@]}" "${includes[@]}" "$here/pipeline.cpp" "$work/approx/$arch/project.so" \
  -L"$work/$arch/lib" -Wl,-rpath,"$work/$arch/lib" -Wl,-rpath,"$work/approx/$arch" \
  -lopencv_calib3d -lopencv_imgproc -lopencv_core -ldl -o "$work/integrated/$arch/pipeline"
