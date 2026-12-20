#!/usr/bin/env bash
# The verified memory-disambiguation experiment end to end (docs/typed/mem-disambig.md):
#
#  1. `nocompiler compile` builds kernels/kernels.c for RV64 and the checker accepts each
#     kernel (kernels/F.s: the annotations written by hand where the generated ones fail);
#     `safe check --mem-regions` exports each kernel's memory regions;
#  2. bench/ links that same object into a bare-metal program for the CVA6 testbench
#     (the kernels' bytes are compared with the checked ELF's);
#  3. the Verilator model (cva6/build.sh) runs it without and with the region table, on
#     buffers whose page offsets collide (skew 0) and do not (skew 0x800).
#
#   NOCOMPILER  the nocompiler binary (default target/release/nocompiler)
#   SIM         the simulator from cva6/build.sh (default ~/work/vmd-build/vmd_sim)
#   OUT         the working directory (default ~/work/vmd-run)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
NOCOMPILER="${NOCOMPILER:-$repo/target/release/nocompiler}"
SIM="${SIM:-$HOME/work/vmd-build/vmd_sim}"
OUT="${OUT:-$HOME/work/vmd-run}"
KERNELS=(copy_words fir matmul blur3 prefix)
mkdir -p "$OUT"

# 1. build, check, export
regions=()
for f in "${KERNELS[@]}"; do
  "$NOCOMPILER" compile "$here/kernels/kernels.c" --function "$f" -o "$OUT/k-$f" > "$OUT/k-$f.log" 2>&1 || true
  run="$(readlink -f "$OUT/k-$f/current")"
  ann="$run/annotated.s"
  [ -f "$here/kernels/$f.s" ] && ann="$here/kernels/$f.s"
  "$NOCOMPILER" safe check "$ann" --image "$run/linked.elf" --mem-regions "$OUT/$f.regions.json" \
    | grep "^$f:"
  regions+=("$OUT/$f.regions.json")
done
obj="$(readlink -f "$OUT/k-${KERNELS[0]}/current")/clang.o"
elf_checked="$(readlink -f "$OUT/k-${KERNELS[0]}/current")/linked.elf"
for f in "${KERNELS[@]}"; do
  cmp -s "$obj" "$(readlink -f "$OUT/k-$f/current")/clang.o" || { echo "the objects differ"; exit 1; }
done

# 2. the bare-metal program, 3. the runs
cc=(clang --target=riscv64-unknown-elf -march=rv64imac -mabi=lp64 -mcmodel=medany -O2
    -ffreestanding -nostdlib -fno-builtin)
for skew in 0 0x800; do
  b="$OUT/bench-$skew"
  mkdir -p "$b"
  "${cc[@]}" -c "$here/bench/crt0.S" -o "$b/crt0.o"
  "${cc[@]}" -DBUF_SKEW="$skew" -c "$here/bench/bench.c" -o "$b/bench.o"
  ld.lld -T "$here/bench/link.ld" "$b/crt0.o" "$b/bench.o" "$obj" -o "$b/bench.elf"
  python3 "$here/tools/vmd.py" same-bytes "$elf_checked" "$b/bench.elf" "${KERNELS[@]}" > /dev/null
  python3 "$here/tools/vmd.py" hex "$b/bench.elf" "$b/mem.hex"
  python3 "$here/tools/vmd.py" table "$b/bench.elf" "$b/table.hex" "${regions[@]}" > /dev/null
done
# the four runs in parallel (a few million cycles each)
pids=()
for skew in 0 0x800; do
  b="$OUT/bench-$skew"
  for mode in base vmd; do
    args=(+mem="$b/mem.hex" +cycles=30000000)
    [ "$mode" = vmd ] && args+=(+vmd_table="$b/table.hex")
    # each run in its own directory: the model writes its commit trace (trace_hart_0.dasm) there
    mkdir -p "$b/$mode"
    (cd "$b/$mode" && exec stdbuf -oL "$SIM" "${args[@]}" > "$b/$mode.log" 2>&1) &
    pids+=($!)
  done
done
for p in "${pids[@]}"; do wait "$p" || { echo "a run failed (see $OUT/bench-*/*.log)"; exit 1; }; done
for skew in 0 0x800; do
  b="$OUT/bench-$skew"
  python3 - "$b" "$skew" "${KERNELS[@]}" <<'EOF'
import sys
b, skew, names = sys.argv[1], sys.argv[2], sys.argv[3:]
def results(mode):
    lines = open(f"{b}/{mode}.log").read().splitlines()
    r = [int(l.split()[1]) for l in lines if l.startswith("RESULT ")]
    w = [l for l in lines if "waiting on the store buffer" in l]
    return r, w[0].split(": ")[1] if w else "?"
(rb, wb), (rv, wv) = results("base"), results("vmd")
assert rb[-1] == rv[-1], "the checksums differ"
print(f"skew {skew}: checksum {rb[-1]:#x} (equal); load cycles waiting on the store buffer: {wb} -> {wv}")
for n, x, y in zip(names, rb, rv):
    print(f"  {n:<11} {x:>8} -> {y:>8} cycles  ({(x - y) / x * 100:+.1f}% fewer)")
EOF
done
