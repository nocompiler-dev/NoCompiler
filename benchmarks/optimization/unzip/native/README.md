# Info-ZIP unzip 6.0 on Qualcomm AArch64

These measurements cover full extraction from process launch through exit. The baseline is Clang 18.1.3 `-O2`. The candidate replaces only the CRC32 function with the AArch64 CRC instruction implementation. These are local timings of this build. The [cost model](../RESULTS.md) and the proof for a different build are separate from this experiment. This executable has not been formally verified.

| Archive | Original median (ms) | Patched median (ms) | Median paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| Deflated text | 26.05 | 16.37 | 1.59× | 40/40 |
| Deflated binary | 22.12 | 12.63 | 1.76× | 40/40 |
| Stored random bytes | 23.29 | 13.92 | 1.71× | 37/40 |
| 500 small deflated files | 45.87 | 38.70 | 1.19× | 31/40 |

[Raw timings](unzip.csv) record 40 alternating pairs per input after three warmup pairs. The median of the original/patched ratios can differ from the ratio of the time medians. Each run extracted into a fresh directory on WSL2 Linux 6.6.87.2, ext4, CPU 4, with warm caches and buffered writes. No explicit disk flush was timed. The harness compared every file name and byte with Python's ZIP reader outside the timer. An extra archive of lengths 0–64 was checked separately.

## Reproduction

The measurements used [NoCompiler at 61761cc13](https://github.com/nocompiler-dev/NoCompiler/tree/61761cc1352629aab9d029500f3d50cd50dc3d5b/benchmarks/optimization/unzip). Run from the NoCompiler repository root on AArch64 Linux with CRC instructions, Clang and LLVM tools 18 and LLD 22.1.2 on PATH.

```sh
export WORK=$(mktemp -d)
export CC=clang
src=benchmarks/optimization/unzip
bash "$src/fetch.sh"
bash "$src/build.sh" generic
python3 "$src/patch.py" "$WORK/build-generic/unzip" "$src/asm/crc32_x.s" "$WORK/fast"
python3 "$src/mkinputs.py" "$WORK/in"
taskset -c 4 python3 "$src/native/unzip.py" "$WORK" > "$WORK/results.csv"
python3 "$src/native/summary.py" "$WORK/results.csv"
```
