#!/usr/bin/env bash
# Replay the decoded SAD loop theorems and bind both complete code arrays to the ELF.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=${STEREO_WORK:-$here/work}
toolchain=$(cat "$root/lean/lean-toolchain")
export LEAN_PATH=${LEAN_CACHE:-$root/lean/.lake/build/lib/lean}
# Local modules for the actual short-SAD arithmetic and writeback windows.
# Keep their generated objects outside the checkout and OpenCV build root.
proof_cache=$(mktemp -d)
trap 'rm -rf "$proof_cache"' EXIT
export LEAN_PATH="$proof_cache:$LEAN_PATH"
for module in BMSadArithmetic BMSadState BMSadStore BMSadControl BMSadPrefix BMSadIteration BMSadLoop; do
    (cd "$root" && lean "+$toolchain" -o "$proof_cache/$module.olean" "$here/$module.lean")
done
for name in bm_short_a bm_short_b; do
    lean "+$toolchain" "$here/certs/$name.lean"
done
if [ "${REPLAY_ELF:-1}" = 1 ]; then
    python3 "$here/verify_bytes.py" "$work/aarch64/lib/libopencv_calib3d.so.4.12.0" \
        "${1:-$work/bm/libopencv_calib3d.so.412}" --certs bm_short_a bm_short_b
else
    echo "REPLAY_ELF=0: BM theorem replay only; ELF binding skipped explicitly"
fi
