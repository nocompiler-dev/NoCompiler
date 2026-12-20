#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/work}
src=${OPENCV_SOURCE:-$work/src}
arch=${1:-host}
build=$work/$arch
cc=(g++)
if [ "$arch" = aarch64 ]; then
    cc=(zig c++ -target aarch64-linux-gnu.2.28 -mcpu=cortex_a76)
fi
includes=(-I"$build")
for mod in core imgproc calib3d features2d flann; do
    includes+=(-I"$src/modules/$mod/include")
done
"${cc[@]}" -O3 -std=c++17 "${includes[@]}" "$here/bench.cpp" -L"$build/lib" \
    -Wl,-rpath,"$build/lib" -lopencv_calib3d -lopencv_imgproc -lopencv_core -ldl -o "${BENCH_OUTPUT:-$build/stereo-bench}"
