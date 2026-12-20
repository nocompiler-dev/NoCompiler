#!/usr/bin/env bash
# Rebind the four proof-friendly windows to the actual rebuilt library.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
work=${STEREO_WORK:-$here/../work}
nc=${NOCOMPILER:-nocompiler}
out="$work/integrated/proofs"
mkdir -p "$out"
export NOCOMPILER_LEAN_DIR="$root/lean"
failures=0
for name in bounds bt_control left_schedule right_schedule; do
    read -r start size < <(awk -F, -v name="$name" '$1==name{print $3,$4}' "$work/integrated/patch-experimental-schedules.txt")
    end=$(printf '0x%x' "$((start+size))")
    printf 'zone 0\nexit %s\n' "$end" > "$out/relocated-$name.rel"
    python3 "$here/../replay_proof.py" --status region-proved --receipt "$out/relocated-$name.json" -- "$nc" equiv prove "$work/integrated/experimental/libopencv_calib3d.so.412:$start:$end" \
        "$work/integrated/experimental-schedules/libopencv_calib3d.so.412:$start:$end" --full-observations \
        --cert "$out/relocated-$name.rel" --timeout 120 --keep "$out/relocated-$name" || failures=$((failures+1))
done
if (( failures )); then echo "$failures expected proof attempts did not pass" >&2; exit 1; fi
