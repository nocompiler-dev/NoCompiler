#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
work=${STEREO_WORK:-$here/../work}
nc=${NOCOMPILER:-nocompiler}
mkdir -p "$work/review-core"
export NOCOMPILER_LEAN_DIR="$root/lean"
export LEAN_PATH="$root/lean/.lake/build/lib/lean"
(cd "$root/lean" && lake build Tests.Rel.A64Uabd Tests.Rel.A64ApproxVectorDivision NoCompiler.Rel.Approx.IntegerBounds &&
    lake env lean "$here/BMSadSlice.lean" && lake env lean "$here/SubpixelBounds.lean" &&
    lake env lean "$here/ProjectionBounds.lean")
python3 "$here/verify_bm_words.py" "$work/aarch64/lib/libopencv_calib3d.so.412" "$work/bm/libopencv_calib3d.so.412"
(cd "$root" && NOCOMPILER_REQUIRE_ORACLES=1 cargo test --locked -p nocompiler-typed --test a64_vfp --test a64_decode -- --nocapture)
lib="$work/approx/aarch64/project.so"
"$here/prove_row.sh" "$lib"
args=()
for i in 0 4 8 12; do
    args+=(--fp-in "[x0+$i]:1296" --fp-in "[x1+$i]:10..2560" --fp-out "x2+$i")
done
python3 "$here/../replay_proof.py" --optional --receipt "$work/review-core/project-mixed.json" -- "$nc" equiv prove "$lib:project4_exact" "$lib:project4_approx" --target aarch64 --fp32 --approx 0.0001 "${args[@]}" --timeout 60 --keep "$work/review-core/project-mixed"
# Historical automatic mixed-precision row attempt (separate from the decoded proof).
# The checker currently models one output
# element per iteration, while the implementation emits interleaved XYZ.
python3 "$here/../replay_proof.py" --optional --receipt "$work/review-core/project-row-mixed.json" -- "$nc" equiv prove "$lib:project_row64" "$lib:project_row32" --target aarch64 --fp32 --approx 0.0001 \
    --fp-in s0:1296 --fp-in s1:1296 --fp-trip x3:2592 --fp-trip-multiple 4 \
    --fp-array x0:1296 --fp-array x1:10..2560 --fp-aout x2 \
    --timeout 60 --keep "$work/review-core/project-row-mixed"
if [[ ${TRY_BM_SUFFIX:-0} == 1 ]]; then
    diagnostic="$work/review-core/BMSadSuffixAttempt.lean"
    cp "$here/BMSadSlice.lean" "$diagnostic"
    cat >> "$diagnostic" <<'LEAN'
#eval ("optional full suffix check clone a", Stereo.BMSad.suffixAttempt false)
#eval ("optional full suffix check clone b", Stereo.BMSad.suffixAttempt true)
LEAN
    if (cd "$root/lean" && timeout 120 lake env lean "$diagnostic"); then
        echo "Optional full-suffix checker ran; inspect its Boolean result."
    else
        echo "Optional full-suffix checker failed or timed out explicitly."
    fi
fi
