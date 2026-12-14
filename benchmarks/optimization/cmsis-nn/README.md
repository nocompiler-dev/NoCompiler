# CMSIS-NN (and TFLite Micro's CMSIS-NN kernels) on AArch64: hot kernels, faster rewrites, equivalence proofs

CMSIS-NN v8.0.0 (`13c97dbb6f781d4aab38ed34e6e441f42b79aff4`) built as an AArch64 shared library by
`scripts/build.sh`: zig 0.16.0's clang, `aarch64-linux-gnu`, `-O3 -fPIC`, NEON baseline, no `-mcpu`, the
pure-C path (no DSP/MVE on AArch64), F16/F32 off. `libcmsis-nn.so` sha256
`84245fe0c2675e73cc19e3e936c842c37cffe65143b320b17d8db3f0c4ab2d41`.
The Cortex-M (Thumb-2) side is in `cortex-m/` (another agent's work).

TFLite Micro (`dfa2fe57c3cb6bb3460dac5e3d001176349ae8f1`) is built with `OPTIMIZED_KERNEL_DIR=cmsis_nn` by
`../tflm/scripts/build.sh`; its `person_detection_test` and `micro_speech_test` are linked against
`libtflm.so` and this `libcmsis-nn.so`, so the tests run the library that is patched here.

Cycle numbers are **llvm-mca estimates** (LLVM 23, `-mcpu=cortex-a78ae`), not measurements. Instruction
counts are **measured** under qemu-aarch64 (`../tflm/scripts/qprof.py`: every translated block's length
times its executions, from qemu's `-d in_asm,exec,nochain`; no TCG plugins needed).

## Profile (where the time goes)

qemu instruction counts, whole test (two inferences for person detection, six audio cases for micro_speech):

| Function | person_detection (29.09M) | micro_speech (22.19M) |
| --- | --- | --- |
| `arm_nn_mat_mult_nt_t_s8` (1x1 conv) | 53.8% | |
| `arm_depthwise_conv_3x3_s8` | 33.7% | |
| `arm_depthwise_conv_s8` | 6.5% | 18.7% |
| TFLM kiss_fft `kf_work` (fixed16) | | 36.4% |
| TFLM `Sqrt32`, `MaxAbs16`, `FilterbankAccumulateChannels` | | 4.9%, 3.4%, 3.0% |

clang auto-vectorizes most of CMSIS-NN's pure-C loops on AArch64 (`smull`/`saddw` dot products, a NEON
requantization); what is left is in how it builds vectors.

## Recipe

| Step | Command |
| --- | --- |
| build both libraries and the two tests (into `~/work/tflm/out`) | `../tflm/scripts/build.sh` |
| profile | `../tflm/scripts/qprof.py --lib libtflm.so --lib libcmsis-nn.so --env LD_LIBRARY_PATH=. [--blocks F] -- ./person_detection_test` |
| patch a candidate into a copy | `scripts/patch.py IN.so OUT.so VA SIZE CAND.s` |
| live registers at an address | `scripts/live.py LIB START SIZE ADDR…` |
| identity certificate (cuts at the loop heads, live registers and vector halves equal) | `scripts/idcert.py LIB START SIZE --skip LO:HI …` |
| differential test | `harness/dwdiff.c` (dlopen both libraries; random shapes, offsets, multipliers, shifts) |

## Patches

| Function | Change | qemu insns (person_detection) | llvm-mca a78ae (per inner iteration) | Differential | Proof |
| --- | --- | --- | --- | --- | --- |
| `arm_depthwise_conv_3x3_s8` | the three taps of a kernel row: `ldr s` of 4 input and 4 kernel bytes, `saddw` of the input offset, `sshll` + `mla` (16 → 7 insns per tap; the zero-padding test hoisted to one `tbnz`) | 9.81M → 5.87M (−40%); whole test 29.09M → 25.16M | 48.1 → 9.1 cycles, 59 → 26 insns (RThroughput 30 → 9) | `harness/dwdiff.c`: 5,283 random cases, 0 differ | not proved (below; `certs/dw3x3_taps.rel`) |
| `arm_nn_mat_mult_nt_t_s8` | 16-column loop: the 8 products of a 2×2 block folded pairwise (`sadalp`) into the 4 accumulators the preheader seeds, instead of `saddw`/`saddw2` into 16 (31 → 24 insns per iteration). The other 12 keep their start values, so the unchanged epilogue's add tree and `addv` give the same sums | 15.65M → 14.24M (−9%) | 12.1 → 8.1 cycles (RThroughput 12 → 8) | `harness/mmdiff.c`: 6,000 random cases, 0 differ | not proved (below; `certs/matmul_nt_t_sadalp.rel`: lane sums equal at the loop head) |

Both patched libraries pass person_detection_test (scores unchanged) and micro_speech_test. Each harness was also
run against a deliberately broken patch, and it flagged it (149 of 500 and 193 of 262 cases differ).

Patched libraries (from `scripts/patch.py`, in place): `libcmsis-nn.dw3x3.so`
`dc6f60bd739554006ffdbbd016c95fd93a03641647587e4f8fd0fba763ff60d4`, `libcmsis-nn.mm.so`
`bcbcdc09514257a29667e5b09a5979358645ef5fad662a444da7d8ed22166eb0`.

Combined (both patches, byte-for-byte the union of the two): `libcmsis-nn.all.so`
`63cc639a86cb516c27fa194eba7ede087374353354ee052092c16351b1b04e8a`. Both tests pass with it, and
person_detection_test runs 29.09M → 23.75M instructions under qemu (−18.4%).

## Proof status

Neither in-place proof is done yet. The certificates are identity certificates from `scripts/idcert.py`:

- a cut at every loop head, binding the live general registers and the live vector halves;
- the return address saved in the prologue as a frame slot (`slot L sp - 88 8 = x30`);
- for mat_mult, the 16 accumulators bound separately on each side, with one fact per 2×2 group that their
  32-bit lane sums are equal;
- for dw3x3, the shift vector `v6` (loaded from `.rodata`) as a cut variable.

**Frame separation (done).** Both functions save `x30` in the prologue. Between the last cut and the `ret`, they
store output bytes through pointers from the arguments (`strb w14, [x3]`), and the reload of `x30` must pass
those stores. A certificate line `frame F` makes the theorem `PartialEquivF F`
(`lean/NoCompiler/ISA/AArch64/Rel/Frame.lean`). It is partial equivalence over the runs in which each `str`/`stp`
through a base register other than sp misses `[sp, sp + F)`, sp as the store finds it. After the prologue's
`sub sp, sp, #F`, that range is the function's own frame, and AAPCS64 gives the assumption. The report lists it
under `assumptions`. The checker adds the same fact to the path at each such store (`Gen.Isa.framed`, proved
sound in `Rel/Checker/Gen/Frame.lean`, which other instruction sets reuse with their own store addresses). In both
functions every non-sp store is a `strb`/`str` through an argument pointer, and nothing takes the address of sp.

**dw3x3.** The checker gained the instructions the loop uses: vector `ushl`/`sshl` by a register and
`usra`/`ssra` (Lean lowering proved against upstream's evaluator; IR lifts checked against qemu).

The Rust check of the certificate now explores the entry segment to the loop-head cut 0x185e0 (it stopped
at `ushl`, then `ssra`, before). There, one right-side byte of the accumulator `v7` is not shown equal to the
cut's binding, a 32-bit lane product that the solver does not settle. That check takes 892 s. The compiled Lean
check (`REL_STAGE1_NOCHECK=1`) did not finish within 30 minutes and was stopped.

**mat_mult.** The Rust check of the certificate (`REL_CERT_EXPLAIN=1 REL_SEARCH_ONLY=1`) does not finish within
15 minutes (20 cuts, the 16 split accumulators).

Logging the slow queries (`REL_SEARCH_SLOW=FILE`) shows where the time goes:

- about a quarter are loads through spilled argument pointers checked against the spill stores, which cannot be
  separated (the frame assumption covers stores only) and give the same term on both sides;
- most of the rest are the `andP` simplification of vector halves rebuilt from their bytes.

The certificate also has `pre sp >=u 0x10000` (Linux maps nothing below `mmap_min_addr`).

**Not covered by the theorem.** `Obs.Eq` compares the pc, the results, x19–x29, sp and memory outside the stack
zone, but not the vector registers. AAPCS64 makes the low halves of v8–v15 callee-saved. The mat_mult candidate
writes v8–v10, which the original also uses there, and the unchanged prologue and epilogue save and restore
`d8`–`d10`. The theorem does not show this; it is checked by reading the code.
