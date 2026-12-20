#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/work}
source=${OPENCV_SOURCE:-$work/src}
mkdir -p "$work"
if [ ! -d "$source" ]; then
  git clone --depth 1 --branch 4.12.0 https://github.com/opencv/opencv.git "$source"
fi
test "$(git -C "$source" rev-parse HEAD)" = 49486f61fb25722cbcf586b7f4320921d46fb38e
arch=${1:-host}
args=()
if [ "$arch" = aarch64 ]; then
  args=(-DCMAKE_TOOLCHAIN_FILE="$here/../scripts/toolchain/aarch64-zig.cmake" -DCPU_BASELINE=NEON -DCPU_DISPATCH= -DCMAKE_CXX_FLAGS=-mcpu=cortex_a76 -DCMAKE_C_FLAGS=-mcpu=cortex_a76)
fi
cmake -S "$source" -B "$work/$arch" -G Ninja "${args[@]}" \
  -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS_RELEASE='-O3 -DNDEBUG' -DCMAKE_CXX_FLAGS_RELEASE='-O3 -DNDEBUG' \
  -DBUILD_LIST=calib3d -DBUILD_SHARED_LIBS=ON -DBUILD_TESTS=OFF -DBUILD_PERF_TESTS=OFF \
  -DBUILD_EXAMPLES=OFF -DBUILD_opencv_apps=OFF -DBUILD_JAVA=OFF -DBUILD_opencv_python3=OFF \
  -DWITH_IPP=OFF -DWITH_OPENCL=OFF -DWITH_TBB=OFF -DWITH_OPENMP=OFF -DWITH_ITT=OFF \
  -DWITH_CAROTENE=OFF -DWITH_KLEIDICV=OFF -DWITH_EIGEN=OFF -DWITH_LAPACK=OFF -DWITH_PROTOBUF=OFF
cmake --build "$work/$arch" -j "${JOBS:-8}"
