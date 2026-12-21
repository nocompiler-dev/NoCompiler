# OpenCV CPU stereo vision (AArch64)

Industrial pilot, OpenCV 4.12.0, commit
`49486f61fb25722cbcf586b7f4320921d46fb38e`. Customer-reported point cloud
latency is approximately 700 ms on an unidentified CPU and 100 ms on CUDA.
The provisional target is Cortex-A76 (Raspberry Pi 5). The goal is 100 ms for
the complete customer pipeline.

**Result.** Four actual AArch64 shared-library patch sets were built and tested.
The experimental set reduces executed instruction slots in the BT and 3-way
aggregation inner loops by 2.5–5.5% on a small QEMU trace; the Cortex-A76 model
predicts modest loop gains. The full-size QEMU measurements show no consistent
speedup. A separate five-window schedule/scalar set has exact partial-equivalence
theorems in Lean for its individual slices, with byte checks against the actual
ELFs. The larger experimental loops have arithmetic lemmas and differential
tests, but their machine-level equivalence is still open. A separate StereoBM short-SAD rewrite reduces emulated disparity time
by roughly 10–13% in the first paired run (a second run was mixed at D=128), while preserving byte-for-byte
outputs in the tested configurations. The 100 ms objective has not been
demonstrated on A76 hardware.

## Setup and measurement

- The native host has an AMD EPYC 9R14, Linux x86-64, 16 logical CPUs, GCC 11.5.0,
  OpenCV Release `-O3`, SSE3 baseline with dispatch through AVX512_SKX.
- The AArch64 ELF uses Zig 0.16.0 (Clang 21.1.0), target
  `aarch64-linux-gnu.2.28`, `-mcpu=cortex_a76 -O3`, NEON baseline, no
  dispatch. Built per the adjacent OpenCV benchmark toolchain with calib3d
  enabled, using OpenCV's pthread backend. IPP, OpenCL, TBB, OpenMP and
  third-party HALs disabled. QEMU 11.0.0 user-mode with Debian AArch64 glibc
  2.36 sysroot executes the AArch64 binary on the EPYC host.
- No Pi 5 was available. QEMU elapsed time includes translation/emulation and
  host scheduling. It cannot be interpreted as Pi 5 timing. LLVM-MCA 23.1.6
  Cortex-A76 numbers are model estimates (including loop-carried dependencies),
  and the QEMU trace counts guest instruction slots.
- Frame size 2592 × 1944 (5,038,848 pixels), rectified synthetic textured
  grayscale pair with horizontal displacement D/3 and randomized border,
  seed 123. D = 64, 128, 256; minDisparity = 0, blockSize = 5,
  P1 = 200, P2 = 800, preFilterCap = 31, uniquenessRatio = 10,
  disp12MaxDiff = 1, speckle filtering disabled. StereoBM uses blockSize = 9
  and its defaults. Mode 0 = SGBM (5 paths), 1 = HH (8 paths),
  2 = SGBM_3WAY, 3 = HH4 (4 paths), 4 = BM in this harness.
- The matcher generates signed fixed-point disparity (16 units per pixel).
  We convert to float, then call `reprojectImageTo3D` with an illustrative Q
  matrix, handleMissingValues=true, CV_32FC3 output. Timed phases include
  matching, then conversion plus reprojection, and their sum. Input creation,
  warm-up, hashes and file writes are outside the measured intervals. A warm-up
  precedes three host and two primary QEMU timed repetitions.
  There is no camera acquisition, rectification, filtering, transfer, or point
  cloud serialization in these timings. Customer data and calibration are needed.

### Native baseline (median ms)

| Algorithm | D | 1 thread disparity | 4 threads disparity | 4 threads convert + XYZ | 4 threads total |
| --- | ---: | ---: | ---: | ---: | ---: |
| SGBM | 64 | 679.8 | 704.0 | 22.2 | 726.4 |
| SGBM | 128 | 1182.4 | 1175.6 | 21.9 | 1197.5 |
| SGBM | 256 | 2320.0 | 2334.4 | 21.8 | 2356.2 |
| 3WAY | 64 | 488.4 | 127.4 | 22.1 | 149.5 |
| 3WAY | 128 | 777.6 | 203.8 | 22.2 | 225.9 |
| 3WAY | 256 | 1381.9 | 393.5 | 22.0 | 415.6 |
| BM | 64 | 223.2 | 61.6 | 22.3 | 83.8 |
| BM | 128 | 354.0 | 93.7 | 22.2 | 115.8 |
| BM | 256 | 609.4 | 153.6 | 22.0 | 175.6 |

[Raw host samples](results/host.csv). The ordinary SGBM path does not improve
with a higher OpenCV thread setting; 3WAY and BM use stripes. The modes and
BM compute different disparities. The BM 64 result is a reference point if
the customer accepts different matching quality, and applies to this EPYC
host only.

## Profile and actual hot binary regions

A separate SIGPROF sample run on the native baseline, one thread, D=128,
four timed disparity calls, samples the interrupt PC within each ELF, then
maps it to symbols by `llvm-nm -S -C`. Timer interval requested 1 ms; only
474 SGBM and 308 3WAY samples were delivered, so percentages are approximate.
The native compiler uses different SIMD and inlining than the AArch64 build.

| Native hotspot | SGBM | 3WAY |
| --- | ---: | ---: |
| calcPixelCostBT | 11.8% | 17.9% |
| StereoSGBMImpl::compute (includes inlined computeDisparitySGBM) | 86.1% | — |
| accumulateCostsLeftTop&lt;true&gt; | — | 29.5% |
| accumulateCostsRight&lt;true&gt; | — | 28.9% |
| getRawMatchingCost | — | 13.0% |
| impl&lt;true&gt; (other work) | — | 7.8% |

[Profile counts, SGBM](results/profile-0-summary.csv) and
[3WAY](results/profile-2-summary.csv).

The pinned source is `modules/calib3d/src/stereosgbm.cpp`.
`calcPixelCostBT` (line 173) computes clipped horizontal derivatives and
raw-pixel Birchfield–Tomasi interval distances for two channels per image
channel. The SIMD inner loop loads 16 disparities, uses unsigned saturating
subtraction/min/max, widens the byte costs, shifts by 0 or 2 and adds into
signed saturating halfword accumulators. `computeDisparitySGBM` (line 490)
maintains directional costs and minima. For 3WAY, the left/top recurrence
(line 1779) operates on 8 signed short lanes at a time and preserves the previous
top disparity block before its in-place update. Right aggregation (line 1901)
also updates total costs and tracks the index of a lane minimum. The compiled
`impl<true>` uses the vector-aligned disparity specialization for all three
requested D values. The separate `<false>` functions and scalar tails have
different behavior and are outside these aggregation edits.

The AArch64 symbols are `calcPixelCostBT` at 0x168680 (0xe60 bytes),
`SGBM3WayMainLoop::impl<true>` at 0x169500 (0xab8 bytes), and
`StereoSGBMImpl::compute` at 0x16c060 (0x2380 bytes). The latter contains
inlined general aggregation. The byte windows below were located by real
ELF disassembly and traced on actual guest execution.

## Binary changes

`patch_stereo.py` assembles original windows and verifies their bytes against
the baseline ELF before emitting equal-size patches, validates the containing
function hashes, and refuses unrecognized layouts. Branches within the
optimized loops are reassembled with a local label; any space after the
branch is padded with NOPs and executes only on the loop's final fallthrough.
No OpenCV source is modified.

### Experimental set (five windows, four transformations)

| Window (virtual addresses, end exclusive) | Transformation | Restrictions / status |
| --- | --- | --- |
| 0x168f78–0x168f7c and 0x169100–0x16915c | duplicate 8-bit shift count, shift before widening, remove one vector operation | shift count exactly 0 or −2, as selected by BT channel; v5 is consumed only by the shifts in this function |
| 0x169964–0x1699ec | left/top common cost load reused, post-index first load | horizontal output and current cost volume disjoint, allocated separately by BufferSGBM3Way; live scratch values at continuation checked by inspection |
| 0x169be0–0x169c5c | replace subtract/mask/add index update with `bit` select, keep tie rule (most recent block index) | `impl<true>`, nonnegative signed-short disparity indices, D≤32767, including 64/128/256 |
| 0x16d070–0x16d080 | standard aggregation independent SQADD/SMIN reordered | exact slice theorem |

Saturation order of path costs, penalty calculations, output stores and
edge handling are retained. The right-index transformation relies on the
nonnegative short index bound and therefore the experimental library is
restricted to the tested disparity range and relevant modes; it is not a
general replacement for arbitrary OpenCV inputs. FPSR is not observed by
the slice checker. Within the stated index bound, the eliminated saturating
arithmetic cannot saturate. Other sat operations are unchanged.

### Instruction and model evidence

Cortex-A76 model, cycles per iteration from 1,000 repeated copies of the
actual inner-loop body (fallthrough-only padding omitted), and QEMU executed
slots from 96×32, D=64, one warm-up plus one measured call, seed 123.

| Kernel | Slots/steady iteration | MCA cycles/iteration | Small QEMU guest slots (mode) |
| --- | ---: | ---: | ---: |
| BT | 23 → 22 | 12.016 → 11.017 | 376832 → 364544, −3.26% (SGBM); 588800 → 569600, −3.26% (3WAY) |
| Left/top | 34 → 33 | 20.001 → 20.001 | 670208 → 653312, −2.52% (3WAY) |
| Right | 31 → 29 | 15.019 → 14.017 | 611072 → 577280, −5.53% (3WAY) |
| General schedule (4 insn slice) | 4 → 4 | 4.004 → 4.004 | 65536 → 65536 (SGBM) |
| BT scalar bounds (separate slice) | 8 → 8 | 3.005 → 2.671 | not traced |

The left/top model block throughput improves from 15.0 to 14.3 cycles, while
the measured model total cycles remain the same due to dependencies. A
single-loop model does not model cache misses, memory bandwidth, or the
surrounding paths. Guest tracing counts only the listed windows, not the
whole program. See [MCA data](results/mca.csv),
[trace counts](results/trace-counts.csv), and `trace_counts.py`.

### Full frame AArch64 QEMU measurements (ms)

Both variants use four OpenCV threads. Primary run medians of two measurements,
with separate baseline and patched passes. Each entry is disparity / total
(convert + XYZ included).

| Mode | D | Baseline | Experimental |
| --- | ---: | ---: | ---: |
| SGBM | 64 | 9493.8 / 10849.7 | 9646.9 / 10994.1 |
| SGBM | 128 | 17929.8 / 19287.1 | 17646.2 / 18998.0 |
| SGBM | 256 | 32530.2 / 33883.7 | 33655.9 / 35019.8 |
| 3WAY | 64 | 1867.7 / 3219.3 | 2106.0 / 3494.6 |
| 3WAY | 128 | 4240.0 / 5591.1 | 4137.4 / 5533.0 |
| 3WAY | 256 | 6185.2 / 7542.9 | 6474.0 / 7855.5 |

The separate interleaved 3WAY run (one timed iteration per case) measured
disparity 1870.5 → 1895.9, 3368.0 → 3416.3, 6199.4 → 6304.6 ms, respectively.
The patched variant was approximately 1.4–1.7% slower in that run. Variability
between the passes (especially D=128) and concurrent workloads on this host
preclude a reliable small elapsed-time gain. This is emulation evidence only.
[Raw primary baseline](results/baseline.csv), [patched](results/patched.csv),
[interleaved baseline](results/paired-baseline.csv),
[interleaved patched](results/paired-patched.csv).

### Separate schedule/scalar patch set

The five explicit-exit Lean certificates cover these original and patched
instruction arrays (each slice at the same link address).

| Slice | Addresses | Change |
| --- | --- | --- |
| [BT bounds](certs/bounds.lean) | 0x1690b0–0x1690d0 | reuse comparison for min and max, preserve final NZCV |
| [BT control](certs/control.lean) | 0x16914c–0x169158 | compare before independent pointer increment |
| [Left/top](certs/left_schedule.lean) | 0x16997c–0x169984 | reorder independent SQADD and SMIN |
| [Right](certs/right_schedule.lean) | 0x169bf8–0x169c00 | reorder independent SQADD and SMIN |
| [General](certs/general.lean) | 0x16d070–0x16d080 | same as experimental general slice |

The slice theorems have no SIMD index or memory-separation preconditions. Each
theorem is about one slice under common-entry NoCompiler `RelEntry`
conditions (running state, x30 outside both slices and 4-byte aligned),
equivalent observations for runs that both exit, all GPRs,
all NZCV flags, every SIMD register bit and all memory bytes at the
continuation. All five replay with `decide +kernel` using only
`propext`, `Classical.choice` and `Quot.sound` (see the
`*-kernel.txt` artifacts). No compiler axioms remain in these slice
theorems. These are **partial** equivalence theorems; they do not prove
termination, fault freedom, FPSR or memory access traces, enclosing function
correctness, load-time binding, or whole-program equivalence. The ISA model
is the repository's tested machine-code model. The actual executable bytes
of each code array and all bytes outside the windows are checked by
`verify_bytes.py` (host-side audit).

In a separate two-repeat interleaved 3WAY measurement (D=64/128/256),
baseline disparity medians were 1926.4/3358.2/6155.7 ms, schedule variant
1908.9/3407.1/7003.1 ms. Total medians were
3278.4/4711.0/7510.2 ms vs 3264.1/4758.1/8356.0 ms.
The tiny 64-disparity improvement is within the observed variance.
[Schedule baseline](results/sched-baseline.csv),
[schedule variant](results/sched-schedules.csv).
Isolated bounds and control tests at D=64 also showed no reliable gain.

## Correctness evidence and limitations

- Experimental patched AArch64 disparity and XYZ arrays compared byte for
  byte against the original for all six 5MP SGBM/3WAY × D cases, and 24 small
  cases across all four SGBM modes, D=64/128/256, grayscale and RGB.
  Also 18 padded-stride cases at 385×97, grayscale, SGBM/3WAY, constant,
  independent random and repeating stripe inputs.
  The schedule/scalar set matched at all three 5MP 3WAY disparities and in a full replay of the same 42 smaller input configurations.
  FNV-1a hashes in the CSV files help identify results, but actual comparisons
  used `cmp` on all output bytes. A deliberately inverted selection mask
  (`bif` instead of `bit`) was detected by the small 3WAY differential test.
  See [small baseline](results/small-baseline.csv),
  [patched](results/small-patched.csv), [edge baseline](results/edge-baseline.csv),
  [patched](results/edge-patched.csv), [mutant](results/mutant-mutant.csv).
- `LaneIdentities.lean` proves the shift-before-widening identity for all
  byte values at shifts 0/2, and the saturating index-update identity for
  all nonnegative 16-bit indices and both mask cases. These are lane-level
  bitvector theorems, not machine-code loop proofs.
- Initial NoCompiler `equiv check` attempts on BT, left/top and right
  reported timeouts or insufficient usable sample pairs/no cut alignment.
  Default ABI-level check observations leave SIMD unconstrained. An
  isolated instruction identity probe using the full-observation checker
  and explicit exits rejected `cmeq v7.8h, v5.8h, v16.8h`; the other 84
  distinct non-branch original words in the tested windows were accepted.
  The current checker does support several saturating and min/max operations,
  unlike older documentation. The larger rewrites still require relational
  SIMD loop invariants, live-out reasoning, and memory-separation proofs.
  [Probe output](results/instruction-support.txt).
- The first CLI full-observation attempts on isolated general/bounds
  windows timed out. The actual continuation address was missing from the
  generated certificate. Adding explicit `exits` at the real link address
  and replaying the minimal Lean modules with the existing ExactVec
  checker succeeds. The CLI's generic `proof check` audit rejected the
  standalone modules because the vendored Arm64 import closure was classified
  as untrusted, and the first direct ELF binding attempt with explicit exit
  encountered missing built `Model/Adequacy.olean`. Rebuilding that
  dependency in a separate local cache and supplying explicit exits allowed
  the CLI to return `region-proved` for all five actual ELF-linked slices. These are native-mode partial
  region results with compiler axioms for ELF parsing/binding and checker
  evaluation, as listed in the JSON receipts. The kernel-only slice theorems
  above provide a separate evidence level without compiler axioms. The
  CLI results bind the recorded SHA-256s and observe all GPRs, NZCV,
  SIMD bits and data memory at the exit; they explicitly report false for
  entry/live-out verification, termination, whole-function equivalence,
  redistribution and optimization verification. See
  [general linked](results/general-linked-retry.json),
  [bounds linked](results/bounds-linked.json),
  [left linked](results/left_schedule-linked.json),
  [right linked](results/right_schedule-linked.json),
  [control linked](results/control-linked.json).
  This level of proof is still a region result rather than a deployment
  theorem.

## Other kernels and the 100 ms target

### StereoBM SAD update (optional experimental patch)

The pinned `stereobm.cpp` horizontal SAD update uses byte absolute
differences, signed/unsigned widening, additions and outgoing subtraction
(lines 501–505); the vertical update and winner search are fused
(lines 569–589). The AArch64 build inlines work in
`FindStereoCorrespInvoker::operator()` at 0x1610a0. The `useShorts()`
predicate is preFilterCap ≤31 and SADWindowSize ≤21. Prefiltered pixels
lie in [0, 2*preFilterCap], so differences ≤62 and each horizontal SAD ≤1302.
The two short-SAD steady loops at 0x165cc8–0x165d10 and
0x166fe8–0x167030 use UABD, then 8 widening/saturating operations.
The candidate computes the incoming-outgoing delta with USUBL/USUBL2
and adds it to the old short SAD in four instructions. The bound ensures
no saturation in the original; outgoing differences are nonnegative
signed bytes. The 32-bit SAD path is untouched.

The Lean proof uses the actual decoded words of both clones and the trusted
AArch64 evaluator. `prefixA_actual` and `prefixB_actual` execute the common five
instructions, including the UABD, ring store and SAD pair load, subject to
explicit read/write permissions. The ring store and subsequently loaded
32-byte SAD region have disjoint modular byte addresses, and
`ring_store_preserves_sad` proves the two loads are unchanged by that store.
`prefix_ranges` derives bounds on the loaded vectors. Before the common STP,
v16 and v18 agree, FPSR agrees (the baseline saturation predicates are false),
and the complete state agrees after normalizing PC and v17/v19/v20. Both STP
writes, pointer increments, comparison and actual backedges are composed,
with four NOPs executed only on replacement fallthrough.

`loopA_equiv` and `loopB_equiv` in `BMSadLoop.lean` prove equivalence for any
finite iteration fuel, conditional on `LoopValid` holding at each reached
original loop head. The entry points are 0x165cc8 and 0x166fe8, and the common
fallthroughs are 0x165d10 and 0x167030. `head_pcA`/`head_pcB` prove each valid
iteration returns to the head or reaches that exit. `loopA_pc`/`loopB_pc`
compose that fact for every finite run. Both sides stop together when leaving
the head. The theorem compares the entire state (including memory, GPRs,
FPSR, and condition flags), with only v17/v19/v20 masked and PC separately
compared exactly. The replacement's common prefix plus its first USUBL
overwrites all three scratch registers before reading them, which closes the
backedge relation even when those values differ at the next entry.

The mathematical window-content invariant is `h = rest + outgoing`, where
`0 <= rest <= (window-1)*62` and `0 <= incoming,outgoing <= 2*preFilterCap`.
`prefix_bounds_of_window` derives actual loaded lane bounds from this witness
and the short-path parameter limits. `sad_updated_range` proves the actual
arithmetic lane becomes `rest+incoming` and stays ≤1302; the intermediate
unsigned addition is ≤1364. Bounding the old SAD and two deltas independently
is insufficient to preserve the window-content invariant. `LoopValid` still
requires the caller to establish the content and permission invariants at
all reached heads, including the ring initialization, pointer bounds, and
separation from code and future unread data. It is a conditional decoded
execution theorem, with the `Step`/`Reach` trace linkage and the
surrounding-function exit liveness of v17/v19/v20 remaining open. The theorem
therefore does not discharge all OpenCV caller obligations or constitute a
redistribution proof.

`prove.sh` replays the Lean theorems and `verify_bytes.py` audits the complete
word arrays against both linked ELF files. The kernel axiom reports contain
only `propext`, `Classical.choice`, and `Quot.sound`. The automatic relational
lifter is not needed for these direct evaluator proofs.

The Cortex-A76 model changes 18 →14 instructions/iteration and
11.010 →10.009 cycles/iteration (block throughput 10.0 →8.7).
Small 96×32 BM trace exercised the first clone with 8448 entries,
152064 →126720 guest slots (−16.7% including padding). The second clone
was not entered in that trace. The lane identity `bmShortDelta` is proved
by bitvector decision under the stated range constraints. The earlier automatic NoCompiler
loop check rejects on unsupported integer lift at the original UABD
(offset 4 in the isolated loop). See
[BM check](results/bm_short_a-check.json). The direct evaluator proof above establishes the conditional loop result.

A first paired 5MP QEMU run (four threads, one timed iteration) measured
disparity 901.9→811.2, 1555.1→1367.6, 2776.8→2421.6 ms for D=64/128/256
(10.1%, 12.1%, 12.8% reductions). The corresponding total times were
2247.8→2158.5, 2910.3→2714.5, 4126.5→3828.3 ms.
A second paired run (two timed iterations per case) measured disparity
930.4→811.2, 1564.2→1664.7, 2755.5→2516.3 ms respectively. The D=128
case was slower amid pronounced host timing variability; D=64 and D=256
showed reductions of 12.8% and 8.7%. See
[second baseline](results/bm-pair-baseline.csv) and
[second patched](results/bm-pair-bm.csv). All full-frame disparity and XYZ
arrays were byte-identical. An 18-case
test using caps 1/31/63, blocks 5/21/23, noise/stripes, padded stride,
D=64 exercises short/32-bit dispatch boundaries and also matched exactly.
[BM baseline](results/bm-baseline.csv), [BM patched](results/bm-bm.csv).
This is measured emulated execution and needs physical A76 timing.

### Reprojection (optional schedule patch)

`stereo_geom.cpp` reprojects via a double-precision Q matrix and
homogeneous division. At 0x157ae0 the compiled function has scalar fused
multiply-adds, reciprocal division and multiplications, and a two-lane
double vector path. Two schedule windows move FDIV ahead of independent
instructions without changing operands or rounding (scalar
0x158208–0x15821c, vector 0x1583d4–0x1583dc). The scalar slice
[certificate](certs/reproject_scalar.lean) replays kernel-only with all
observations as above, and the [actual ELF-linked replay](results/reproject_scalar-linked.json)
returns `region-proved` in native mode with the same limitations as the
five stereo slice results. The vector slice checker rejects, and the small
BM trace executes only the vector slice (3072 iterations across warm-up
and one invocation; 6144 slots in both variants). The MCA estimate is
unchanged at 15 cycles/iteration. At 5MP, BM D=64, baseline vs reprojection
candidate conversion+XYZ medians are 1346.3 vs 1346.8 ms under QEMU.
All disparity and XYZ output bytes matched. No reliable gain.
[Reprojection baseline](results/reproject-baseline.csv),
[reprojection patched](results/reproject-reproject.csv).
A faster reciprocal or different FMA ordering risks float output changes.
A fixed-Q specialized implementation would require the customer's exact
matrix and output/invalid-point contract.

For minDisparity=0, the valid 5MP disparity search has
`(2592-D)*1944*D` = 314.5M/613.1M/1162.5M candidate comparisons per frame.
The 100 ms budget therefore needs 3.15/6.13/11.63 billion candidates per
second before accounting for directional paths and output. For example,
the native 3WAY 64 pipeline needs 149.5→100 ms, and with ~22 ms for
conversion/reprojection, disparity needs about 78 ms versus 127 ms
(a 39% reduction). For an illustrative 700 ms baseline, even infinitely
accelerating a kernel covering 58% of runtime leaves 294 ms. A 7×
pipeline gain requires at least 85.7% of runtime to be eliminated in the
infinite-speed limit. The observed kernel reductions cannot deliver that.

Next project inputs should be the customer's actual CPU/board,
compiler/library and build, camera/rectification and full pipeline timings,
disparity range, mode, P1/P2, channels, Q, disparity validity and accuracy
requirements, and representative stereo images. Measure on the 4-core
A76 board with thermal/frequency logging and controlled thread count;
profile wall-clock and PMU/cache/memory behavior. If 3WAY/BM are acceptable,
benchmark them for quality separately. Otherwise pursue larger exact
cost-volume and aggregation improvements (cache traffic, fused operations,
stripe scheduling), prove parameter-specific recurrence invariants, and
revisit conversion/reprojection. No claim of a 7× overall speedup is made.

## Reproduce

The build requires Git, cmake, ninja, GCC, Zig 0.16.0, clang and LLVM binutils,
Python 3, QEMU AArch64 user mode, AArch64 glibc sysroot and NoCompiler/Lean
at repository revision `7e705cd1655d0051bdf70be304701b5c78099f12`. Work products default to the ignored `work/`
directory. The source may be an existing clean pinned OpenCV checkout.

```sh
cd benchmarks/optimization/opencv/stereo
export STEREO_WORK="$PWD/work"
export SYSROOT=/path/to/aarch64-glibc-sysroot
./build.sh host
./build.sh aarch64
./compile-bench.sh host
./compile-bench.sh aarch64
./run.sh host baseline > "$STEREO_WORK/host.csv"

orig="$STEREO_WORK/aarch64/lib/libopencv_calib3d.so.4.12.0"
python3 patch_stereo.py "$orig" "$STEREO_WORK/patched/libopencv_calib3d.so.412" "$STEREO_WORK/windows"
python3 patch_stereo.py "$orig" "$STEREO_WORK/schedules/libopencv_calib3d.so.412" "$STEREO_WORK/windows" \
  --only bounds bt_control left_schedule right_schedule general
python3 patch_stereo.py "$orig" "$STEREO_WORK/bm/libopencv_calib3d.so.412" "$STEREO_WORK/windows" --only bm
python3 patch_stereo.py "$orig" "$STEREO_WORK/reproject/libopencv_calib3d.so.412" "$STEREO_WORK/windows" --only reproject
python3 verify_bytes.py "$orig" "$STEREO_WORK/schedules/libopencv_calib3d.so.412" \
  --certs bounds control general left_schedule right_schedule
python3 verify_bytes.py "$orig" "$STEREO_WORK/patched/libopencv_calib3d.so.412" \
  --certs general --windows 0x168f78:0x168f7c 0x169100:0x16915c 0x169964:0x1699ec 0x169be0:0x169c5c
./differential.sh patched
./differential.sh schedules
./differential.sh bm
python3 patch_stereo.py "$orig" "$STEREO_WORK/mutant/libopencv_calib3d.so.412" "$STEREO_WORK/mutant-windows" --only right --mutate-right
./differential.sh mutant
MODES="0 2" THREADS=4 REPS=2 DUMP=1 ./run.sh aarch64 baseline > "$STEREO_WORK/baseline.csv"
MODES="0 2" THREADS=4 REPS=2 DUMP=1 ./run.sh aarch64 patched > "$STEREO_WORK/patched.csv"
MODES=2 THREADS=4 REPS=2 DUMP=1 ./run.sh aarch64 schedules > "$STEREO_WORK/schedules.csv"
MODES=4 THREADS=4 REPS=2 DUMP=1 ./run.sh aarch64 baseline > "$STEREO_WORK/bm-baseline.csv"
MODES=4 THREADS=4 REPS=2 DUMP=1 ./run.sh aarch64 bm > "$STEREO_WORK/bm-patched.csv"
MODES=4 DISPARITIES=64 THREADS=4 REPS=2 DUMP=1 ./run.sh aarch64 reproject > "$STEREO_WORK/reproject.csv"
```

For native AArch64 timing on a Pi 5, on-device copy or build the matching
AArch64 artifacts and set `NATIVE_AARCH64=1`. If the full ELF hash changes
because of build metadata, `--allow-rebuilt` still requires exact hashes
of all three containing functions at the recorded addresses. For different
generated machine code, re-disassemble and rederive patches and proofs.

```sh
# Profile native, single thread. Use stderr for raw PC samples.
STEREO_PROFILE=1 python3 loaded_calib3d.py --expected "$STEREO_WORK/host/lib/libopencv_calib3d.so.412" -- \
  "$STEREO_WORK/host/stereo-bench" 2592 1944 128 2 1 4 1 123 - \
  > "$STEREO_WORK/profile.csv" 2> "$STEREO_WORK/profile.samples"
python3 profile_summary.py "$STEREO_WORK/host/lib/libopencv_calib3d.so" "$STEREO_WORK/profile.samples"

# Cortex-A76 model; select LLVM-MCA 23.
LLVM_MCA=llvm-mca python3 measure_mca.py "$STEREO_WORK/windows"

# Small guest trace; do not use this run's wall time for performance.
python3 loaded_calib3d.py --expected "$STEREO_WORK/aarch64/lib/libopencv_calib3d.so.412" -- \
  qemu-aarch64-static -d in_asm,exec,nochain -D "$STEREO_WORK/trace.log" \
  -L "$SYSROOT" -E LD_LIBRARY_PATH="$STEREO_WORK/aarch64/lib" \
  "$STEREO_WORK/aarch64/stereo-bench" 96 32 64 2 1 1 1 123 -
python3 trace_counts.py "$STEREO_WORK/trace.log" "$STEREO_WORK/windows" orig

# Build NoCompiler's Lean library in the repository or provide LEAN_CACHE.
# Replay explicit-exit theorems and lane-level identities.
./prove.sh
# Optional full-loop check attempts (the proven ELF replays above are mandatory by default).
ATTEMPT_LOOPS=1 ./prove.sh
```

SHA-256 hashes identify the exact ELFs used in the measurements.

| File | SHA-256 |
| --- | --- |
| Native calib3d | `2c7afec6470e9bff5185e8d025ba335ccf871c073f9bf10cb99bc57ab7f12ee2` |
| AArch64 original | `dc2ce81bd85d051241545fbd77862e6a016b5888159a07e2bd239adc43b67733` |
| AArch64 experimental | `651df7fbc433f8842933bc6b1be27be16fc21a554bb001bb22a3aa9e15b22da2` |
| AArch64 schedules | `34dbf10359b943cbc736e08c09a1c5698ab3b9fb3aa427ffa8a058e129e7c9cf` |
| AArch64 BM experimental | `4cc42f84ccd30c814f7452befdd4266e62b39ed28720f6431ff9ea7357c6ef41` |
| AArch64 reprojection schedule | `838d1e10bedc7e10b3ff15521dfc627964b969cecca2269f1c2f23ebf28b7ca2` |

## Approximate optimization follow-up

See [error-bounded stereo experiments](approx/README.md) for the measured reduced-precision path, subpixel and reprojection variants and proof scope.

The reviewed runners require the requested `libopencv_calib3d.so.412`, reject a baseline copy mislabeled as a variant, and verify the actual loaded dynamic symbols, executable mapping device/inode and ELF SHA-256. Proven replay receipts are checked by `replay_proof.py`; a failed or non-proved receipt makes the replay fail. `ATTEMPT_LOOPS=1` adds explicitly optional attempts, and `REPLAY_ELF=0` selects kernel-slice-only replay. See [reviewed integration](integrated/README.md#identity-verified-full-frame-rerun).
