#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/../work}
src=${OPENCV_SOURCE:-$work/src}
arch=${1:-host}
build=$work/$arch
dest=$work/approx/$arch
mkdir -p "$dest"
cc=(g++)
flags=(-O3 -fno-fast-math -ffp-contract=off -std=c++17)
if [ "$arch" = aarch64 ]; then
  cc=(zig c++ -target aarch64-linux-gnu.2.28 -mcpu=cortex_a76)
else
  flags+=(-march=native)
fi
includes=(-I"$build")
for mod in core imgproc calib3d features2d flann; do includes+=(-I"$src/modules/$mod/include"); done
"${cc[@]}" "${flags[@]}" -shared -fPIC "$here/project.cpp" -o "$dest/project.so"
"${cc[@]}" "${flags[@]}" "${includes[@]}" "$here/bench.cpp" "$dest/project.so" \
  -L"$build/lib" -Wl,-rpath,"$build/lib" -Wl,-rpath,"$dest" \
  -lopencv_calib3d -lopencv_imgproc -lopencv_core -ldl -o "$dest/bench"
"${cc[@]}" "${flags[@]}" "$here/path.cpp" -o "$dest/path"
