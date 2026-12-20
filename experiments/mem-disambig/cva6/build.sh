#!/usr/bin/env bash
# Builds the Verilator model of CVA6 (profile_perf64_axi) with the verified memory
# disambiguation patch, on the testbench of tb/ (docs/typed/mem-disambig.md).
#
#   CVA6_DIR   a CVA6 checkout (default ~/work/cva6) at the commit of cva6.commit, with the
#              submodules core/cache_subsystem/hpdcache and core/cvfpu (+ its
#              src/fpu_div_sqrt_mvp), and verif/patches/hpdcache-bufferable-attribute.patch
#              applied to hpdcache as CVA6's flows do
#   VERILATOR  verilator 5.x (default: on PATH)
#   OUT        the build directory (default ~/work/vmd-build)
#
# The patch (cva6-vmd.patch) is applied when the checkout does not have it yet.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
CVA6_DIR="${CVA6_DIR:-$HOME/work/cva6}"
VERILATOR="${VERILATOR:-verilator}"
OUT="${OUT:-$HOME/work/vmd-build}"

cd "$CVA6_DIR"
if ! grep -q VMD_TAG_W core/include/ariane_pkg.sv; then
  git apply "$here/cva6-vmd.patch"
fi
cp "$here/rtl/vmd_table.sv" core/vmd_table.sv

export CVA6_REPO_DIR="$CVA6_DIR" HPDCACHE_DIR="$CVA6_DIR/core/cache_subsystem/hpdcache"
export TARGET_CFG=profile_perf64_axi
mkdir -p "$OUT"
"$VERILATOR" --build -j "$(nproc)" --no-timing \
  verilator_config.vlt \
  -f config/target/$TARGET_CFG/Flist.cva6 \
  "$here/tb/vmd_tb.sv" \
  --unroll-count 256 -Wall -Wno-fatal \
  -Wno-PINCONNECTEMPTY -Wno-ASSIGNDLY -Wno-DECLFILENAME -Wno-UNUSED -Wno-UNOPTFLAT \
  -Wno-BLKANDNBLK -Wno-style -Wno-lint -Wno-MULTIDRIVEN \
  --top-module vmd_tb --Mdir "$OUT" -O3 \
  --cc --exe "$here/tb/tb.cpp" -o vmd_sim 2>&1 | grep -v "^%Warning" | grep -v "^ *: \.\.\." || true
test -x "$OUT/vmd_sim"
echo "built $OUT/vmd_sim"
