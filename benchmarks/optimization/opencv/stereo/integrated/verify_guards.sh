#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/../work}
src=${OPENCV_SOURCE:-$work/src}
out=$work/integrated/guards
mkdir -p "$out"
includes=(-I"$work/aarch64")
for mod in core imgproc calib3d features2d flann; do includes+=(-I"$src/modules/$mod/include"); done
zig c++ -target aarch64-linux-gnu.2.28 -mcpu=cortex_a76 -O3 -std=c++17 "${includes[@]}" \
  "$here/guard_test.cpp" "$work/approx/aarch64/project.so" -L"$work/aarch64/lib" -Wl,-rpath,"$work/approx/aarch64" \
  -lopencv_calib3d -lopencv_imgproc -lopencv_core -ldl -o "$out/guard_test"
for mode in original disabled enabled padded_disabled padded_enabled; do
  lib="$work/aarch64/lib"
  if [[ $mode == padded_* ]]; then lib="$work/integrated/padded:$lib";
  elif [[ $mode != original ]]; then lib="$work/integrated/experimental:$lib"; fi
  agg=0; if [[ $mode == enabled || $mode == padded_enabled ]]; then agg=1; fi
  check=(python3 "$here/../loaded_calib3d.py" --expected "${lib%%:*}/libopencv_calib3d.so.412")
  if [[ $mode != original ]]; then check+=(--baseline "$work/aarch64/lib/libopencv_calib3d.so.412"); fi
  "${check[@]}" -- qemu-aarch64-static -L "${SYSROOT:?set SYSROOT}" -E "LD_LIBRARY_PATH=$lib" \
    -E "NC_STEREO_AGG8=$agg" -E NC_STEREO_AGG8_AUDIT=1 -E NC_STEREO_SUBPIXEL_BUCKET=0 \
    "$out/guard_test" > "$out/$mode.csv" 2> "$out/$mode.stderr"
done
cmp "$out/original.csv" "$out/disabled.csv"
cmp "$out/original.csv" "$out/padded_disabled.csv"
# Compact accepts the high-uniqueness setting, while padded's scale removal
# uses a narrower guard to ensure the SIMD threshold fits signed 16 bits.
sed -n '4,13p' "$out/original.csv" > "$out/original-unsupported.csv"
sed -n '4,13p' "$out/enabled.csv" > "$out/enabled-unsupported.csv"
cmp "$out/original-unsupported.csv" "$out/enabled-unsupported.csv"
tail -n +4 "$out/original.csv" > "$out/original-padded-unsupported.csv"
tail -n +4 "$out/padded_enabled.csv" > "$out/padded-unsupported.csv"
cmp "$out/original-padded-unsupported.csv" "$out/padded-unsupported.csv"
head -n 3 "$out/enabled.csv" > "$out/compact-supported.csv"
head -n 3 "$out/padded_enabled.csv" > "$out/padded-supported.csv"
cmp "$out/compact-supported.csv" "$out/padded-supported.csv"
python3 - "$out/enabled.stderr" "$out/padded_enabled.stderr" <<'PY'
import sys
for path,n in [(sys.argv[1],16),(sys.argv[2],12)]:
    rows=[line.strip().split(',') for line in open(path) if line.startswith('agg8-audit,')]
    assert len(rows)==n, rows
    assert all(int(r[-1])==0 for r in rows), rows
print('Default/unsupported hashes equal; compact and padded supported hashes equal; 28 stripe audits in range')
PY
