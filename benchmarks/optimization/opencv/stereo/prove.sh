#!/usr/bin/env bash
# Replay the explicit-exit slice theorems, then the arithmetic lane lemmas.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=${STEREO_WORK:-$here/work}
nc=${NOCOMPILER:-nocompiler}
toolchain=$(cat "$root/lean/lean-toolchain")
export NOCOMPILER_LEAN_DIR="$root/lean"
export LEAN_PATH=${LEAN_CACHE:-$root/lean/.lake/build/lib/lean}
for name in bounds control general left_schedule right_schedule reproject_scalar; do
    lean "+$toolchain" "$here/certs/$name.lean"
done
lean "+$toolchain" "$here/LaneIdentities.lean"

"$here/verify_bm.sh"
mkdir -p "$work/proofs"
if [ "${ATTEMPT_LOOPS:-0}" = 1 ]; then
    for name in bt_shift bt_loop left_top right bm_short_a; do
        python3 "$here/replay_proof.py" --optional --receipt "$work/proofs/$name-check.json" -- "$nc" equiv check "$work/windows/$name.orig.s:window" "$work/windows/$name.opt.s:window" \
            --target aarch64 --infer rust --timeout "${CHECK_TIMEOUT:-45}"
    done
fi
if [ "${REPLAY_ELF:-1}" = 1 ]; then
    for spec in 'general 0x16d070 0x16d080' 'bounds 0x1690b0 0x1690d0' \
        'left_schedule 0x16997c 0x169984' 'right_schedule 0x169bf8 0x169c00' \
        'control 0x16914c 0x169158' 'reproject_scalar 0x158208 0x15821c'; do
        read -r name start end <<< "$spec"
        printf 'zone 0\nexit %s\n' "$end" > "$work/proofs/$name.rel"
        variant=schedules
        if [ "$name" = reproject_scalar ]; then variant=reproject; fi
        python3 "$here/replay_proof.py" --status region-proved --receipt "$work/proofs/$name-linked.json" -- "$nc" equiv prove "$work/aarch64/lib/libopencv_calib3d.so.4.12.0:$start:$end" \
            "$work/$variant/libopencv_calib3d.so.412:$start:$end" \
            --full-observations --cert "$work/proofs/$name.rel" --timeout "${PROVE_TIMEOUT:-600}" \
            --keep "$work/proofs/$name-linked"
    done
fi
