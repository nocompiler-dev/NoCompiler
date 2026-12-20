#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
work=${STEREO_WORK:-$here/../work}
nc=${NOCOMPILER:-nocompiler}
out="$work/integrated/proofs"
mkdir -p "$out"
export NOCOMPILER_LEAN_DIR="$root/lean"
# Build the existing sound evaluator/relational proof environment and model lemmas.
(cd "$root/lean" && lake build NoCompiler.ISA.AArch64.Rel.SoundVecInterp NoCompiler.ISA.AArch64.Rel.ExactVec NoCompiler.Rel.Approx.IntegerBounds)
(cd "$root/lean" && lake env lean --root="$here/../approx" -o "$out/SubpixelBounds.olean" "$here/../approx/SubpixelBounds.lean" && lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$2"' _ "$out" "$here/AggregationBounds.lean" && lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$2"' _ "$out" "$here/SelectionMargins.lean" && lake env lean "$here/MachineLanes.lean" && lake env lean "$here/LosslessNarrow.lean" && lake env lean "$here/../approx/BMSadSlice.lean") > "$out/lean.txt"
for slice in bounds control left_schedule right_schedule; do
    (cd "$root/lean" && lake env lean "$here/../certs/$slice.lean")
done > "$out/exact-slices-kernel.txt"
"$here/../verify_bm.sh" "$work/integrated/bm/libopencv_calib3d.so.412" > "$out/bm-loop.txt"
python3 "$here/../approx/verify_bm_words.py" "$work/aarch64/lib/libopencv_calib3d.so.412" "$work/integrated/bm/libopencv_calib3d.so.412" > "$out/bm-words.txt"
# Check the exact encoded words referenced by MachineLanes.lean in the measured ELF.
python3 - "$here/.." "$work/integrated/combined/libopencv_calib3d.so.412" <<'PY' > "$out/machine-words.txt"
import hashlib,pathlib,struct,sys
sys.path.insert(0,sys.argv[1]);from patch_stereo import offset
image=pathlib.Path(sys.argv[2]).read_bytes()
print('elf sha256',hashlib.sha256(image).hexdigest())
for address,word in [(0x169cc8,0x6e356e31),(0x169cd0,0x6e380e31),(0x169d20,0x2f0c84f2),
                     (0x169d24,0x6f0c8692),(0x169cdc,0x6e218631),(0x169ce0,0x4e328632)]:
    actual=struct.unpack_from('<I',image,offset(image,address,4))[0]
    if actual!=word: raise SystemExit(f'{address:#x}: {actual:#x} != {word:#x}')
    print(f'{address:#x},{actual:#010x}')
PY
failures=0
base="$work/aarch64/lib/libopencv_calib3d.so.412"
for spec in 'bounds 0x1690b0 0x1690d0' 'control 0x16914c 0x169158' 'left_schedule 0x16997c 0x169984' 'right_schedule 0x169bf8 0x169c00'; do
    read -r name start end <<< "$spec"
    printf 'zone 0\nexit %s\n' "$end" > "$out/$name.rel"
    python3 "$here/../replay_proof.py" --status region-proved --receipt "$out/$name.json" -- "$nc" equiv prove "$base:$start:$end" "$work/integrated/schedules/libopencv_calib3d.so.412:$start:$end" \
        --full-observations --cert "$out/$name.rel" --timeout 120 --keep "$out/$name" || failures=$((failures+1))
done
# Rebind the nonoverlapping bounds rewrite at the actual new address.
for lib in combined padded-combined; do
    start=$(awk -F, '$1=="bounds"{print $3}' "$work/integrated/patch-$lib.txt")
    end=$(printf '0x%x' "$((start+32))")
    original=experimental; if [[ $lib == padded-combined ]]; then original=padded; fi
    printf 'zone 0\nexit %s\n' "$end" > "$out/$lib-bounds.rel"
    python3 "$here/../replay_proof.py" --status region-proved --receipt "$out/$lib-bounds.json" -- "$nc" equiv prove "$work/integrated/$original/libopencv_calib3d.so.412:$start:$end" \
        "$work/integrated/$lib/libopencv_calib3d.so.412:$start:$end" --full-observations \
        --cert "$out/$lib-bounds.rel" --timeout 120 --keep "$out/$lib-bounds" || failures=$((failures+1))
done
# Replay the FP32 certificates against the exact project.so linked by the
# pipeline, including both decoded mixed-precision row phases.
lib="$work/approx/aarch64/project.so"
"$here/../approx/prove_row.sh" "$lib" > "$out/project-decoded-row.txt"
args=()
for i in 0 4 8 12; do
    args+=(--fp-in "[x0+$i]:1296" --fp-in "[x1+$i]:10..2560" --fp-out "x2+$i")
done
python3 "$here/../replay_proof.py" --status proved --receipt "$out/project-vector.json" -- "$nc" equiv prove "$lib:project4_div32" "$lib:project4_approx" --target aarch64 --fp32 --approx 0.0001 \
    "${args[@]}" --timeout 120 --keep "$out/project-vector" || failures=$((failures+1))
python3 "$here/../replay_proof.py" --status proved --receipt "$out/project-scalar.json" -- "$nc" equiv prove "$lib:coordinate_div32" "$lib:coordinate32" --target aarch64 --fp32 --approx 0.0001 \
    --fp-in s0:1296 --fp-in s1:10..2560 --fp-out s0 --timeout 120 --keep "$out/project-scalar" || failures=$((failures+1))
python3 "$here/../replay_proof.py" --optional --receipt "$out/project-mixed-attempt.json" -- "$nc" equiv prove "$lib:coordinate64" "$lib:coordinate32" --target aarch64 --fp32 --approx 0.0001 \
    --fp-in s0:1296 --fp-in s1:10..2560 --fp-out s0 --timeout 60 --keep "$out/project-mixed-attempt"
if (( failures )); then echo "$failures expected proof attempts did not pass" >&2; exit 1; fi
