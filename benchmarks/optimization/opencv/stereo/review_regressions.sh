#!/usr/bin/env bash
# Real runner negative controls; the requested build root stays untouched.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=${STEREO_WORK:-$here/work}
src=${OPENCV_SOURCE:-$work/src}
base="$work/aarch64/lib/libopencv_calib3d.so.412"
variant="$work/integrated/combined/libopencv_calib3d.so.412"
export STEREO_WORK="$work" OPENCV_SOURCE="$src"
tmp=$(mktemp -d "$work/review-regressions.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
expect_failure() {
  local name=$1 expected=$2; shift 2
  if "$@" > "$tmp/$name.log" 2>&1; then echo "negative control survived: $name" >&2; exit 1; fi
  if ! grep -Fq "$expected" "$tmp/$name.log"; then cat "$tmp/$name.log" >&2; echo "negative control failed for wrong reason: $name" >&2; exit 1; fi
  echo "negative control passed: $name ($expected)"
}
runner=(qemu-aarch64-static -L "${SYSROOT:?set SYSROOT}")
# Missing requested variants must fail before a baseline can execute.
expect_failure run-missing "missing requested calib3d" "$here/run.sh" aarch64 no-such-review-variant
expect_failure differential-missing "missing requested calib3d" "$here/differential.sh" no-such-review-variant
mkdir -p "$tmp/work/aarch64" "$tmp/work/approx/aarch64"
ln -s "$work/aarch64/lib" "$tmp/work/aarch64/lib"
expect_failure approx-missing "No such file or directory" env STEREO_WORK="$tmp/work" DISPARITIES=64 "$here/approx/run.sh" aarch64 subpixel
expect_failure integrated-missing "No such file or directory" python3 "$here/integrated/run.py" --work "$tmp/work" --sysroot "$SYSROOT" --output "$tmp/matrix" --variants baseline cumulative --disparities 64 --width 321 --height 91 --rounds 1
# A mislabeled baseline copy/symlink and actual loader fallback are distinct failures.
ln -s "$base" "$tmp/fake-patched.so"
expect_failure copied-baseline "requested variant resolves to unmodified baseline" python3 "$here/loaded_calib3d.py" --expected "$tmp/fake-patched.so" --baseline "$base" -- true
expect_failure loaded-wrong-elf "mapping/inode mismatch" python3 "$here/loaded_calib3d.py" --expected "$variant" --baseline "$base" -- "${runner[@]}" -E "LD_LIBRARY_PATH=$work/aarch64/lib" "$work/integrated/aarch64/pipeline" 321 91 64 4 123 slant sgbm cv
expect_failure absent-marker "expected one loaded calib3d identity" python3 "$here/loaded_calib3d.py" --expected "$base" -- true
expect_failure absent-projection-frames "missing or duplicate projection-check" python3 "$here/loaded_calib3d.py" --expected "$base" --projection-frames 2 -- "${runner[@]}" -E "LD_LIBRARY_PATH=$work/aarch64/lib" "$work/integrated/aarch64/pipeline" 321 91 64 4 123 slant sgbm cv
# The post-run hash check also detects mutation of the requested mapped-file
# identity, even when a child reports the original path and inode.
cp "$variant" "$tmp/tamper.so"
expect_failure hash-mismatch "loaded calib3d mismatch" python3 "$here/loaded_calib3d.py" --expected "$tmp/tamper.so" -- python3 -c 'import os,pathlib,sys; p=pathlib.Path(sys.argv[1]); st=p.stat(); print(f"NC_CALIB3D_LOADED={p}",file=sys.stderr); print(f"NC_CALIB3D_MAPPED={os.major(st.st_dev)}:{os.minor(st.st_dev)}:{st.st_ino}",file=sys.stderr); p.open("ab").write(b"tamper")' "$tmp/tamper.so"
# Actual positive identity against a patched ELF.
python3 "$here/loaded_calib3d.py" --expected "$variant" --baseline "$base" -- "${runner[@]}" -E "LD_LIBRARY_PATH=$work/integrated/combined:$work/aarch64/lib" "$work/integrated/aarch64/pipeline" 321 91 64 4 123 slant sgbm f32
# A zero exit code cannot turn an unproved receipt into a positive replay.
cat > "$tmp/fake-proof" <<'SCRIPT'
#!/usr/bin/env bash
printf '{"status":"unknown","verdict":"reject","run":{"exit_code":0}}\n'
exit 0
SCRIPT
chmod +x "$tmp/fake-proof"
expect_failure unproved-receipt "expected proved/accept" python3 "$here/replay_proof.py" --status proved --receipt "$tmp/receipt.json" -- "$tmp/fake-proof" equiv prove "$base:0x1000" "$variant:0x1000"
cat > "$tmp/fake-proof" <<'SCRIPT'
#!/usr/bin/env bash
printf '{"status":"proved","verdict":"accept","run":{"exit_code":0}}\n'
exit 1
SCRIPT
expect_failure failed-replay "non-zero exit status" python3 "$here/replay_proof.py" --status proved --receipt "$tmp/receipt.json" -- "$tmp/fake-proof" equiv prove "$base:0x1000" "$variant:0x1000"
# The same identity validation works on the native loader (no PLT address).
python3 "$here/loaded_calib3d.py" --expected "$work/host/lib/libopencv_calib3d.so.412" -- "$work/integrated/host/pipeline" 321 91 64 4 123 slant sgbm f32
# Actual executable checks with finite/invalid/nonfinite mutations on both ISAs.
for arch in host aarch64; do
  build="$work/$arch"; project="$work/approx/$arch/project.so"
  includes=(-I"$build")
  for mod in core imgproc calib3d features2d flann; do includes+=(-I"$src/modules/$mod/include"); done
  cc=(g++); invoke=(); if [[ $arch == aarch64 ]]; then cc=(zig c++ -target aarch64-linux-gnu.2.28 -mcpu=cortex_a76); invoke=("${runner[@]}" -E "LD_LIBRARY_PATH=$build/lib"); fi
  "${cc[@]}" -O3 -fno-fast-math -ffp-contract=off -std=c++17 "${includes[@]}" "$here/approx/projection_checks_test.cpp" "$project" -L"$build/lib" -Wl,-rpath,"$build/lib" -lopencv_calib3d -lopencv_imgproc -lopencv_core -ldl -o "$tmp/test-$arch"
  "${invoke[@]}" "$tmp/test-$arch"
done
# Integration positive control: verify every repeat byte-for-byte and compare
# each variant against its baseline, including both direct-fusion layouts.
python3 "$here/integrated/run.py" --work "$work" --sysroot "$SYSROOT" --output "$tmp/smoke" \
  --variants baseline specialized64 fp32 agg8_padded_plain_f32 agg8_fused_plain_f32 agg8_fused_branchfree \
  --width 321 --height 91 --disparities 64 --rounds 2 > "$tmp/smoke.log"
echo "integration positive control passed (12 mapped-ELF trials and repeated output bytes)"
# Mutate a finite coordinate in an actual output dump to exercise the native
# reference comparator, separately from the measured pipeline's validator.
for name in fp32 specialized64; do
    target="$tmp/smoke/$name-64.xyz"
    cp "$target" "$tmp/save.xyz"
    python3 - "$target" <<'PY'
import array, math, sys
p=sys.argv[1]
a=array.array('f')
with open(p,'rb') as f: a.frombytes(f.read())
i=next(i for i,x in enumerate(a) if math.isfinite(x));a[i]+=1
with open(p,'wb') as f: f.write(a.tobytes())
PY
    expected='projection exceeds contract'; if [[ $name == specialized64 ]]; then expected='exact specialization differs'; fi
    expect_failure "integrated-$name-error" "$expected" python3 "$here/integrated/accuracy.py" "$tmp/smoke"
    mv "$tmp/save.xyz" "$target"
done
