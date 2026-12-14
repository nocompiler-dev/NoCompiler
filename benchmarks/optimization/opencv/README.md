# OpenCV AArch64 kernels: faster rewrites with equivalence proofs

Hot NEON kernels of OpenCV's imgproc/features2d, rewritten by hand in AArch64 assembly and checked against
the compiled originals with `nocompiler equiv prove`. Neither OpenCV sources nor binaries are in this directory:
`scripts/` rebuilds them, and `candidates/` holds only the kernels (`NAME.orig.s`: the original, re-assembled
byte for byte from the built library by `scripts/extract.py`; `NAME.s`: the rewrite).

## Versions and build

| component | version |
|---|---|
| OpenCV | 4.12.0 (commit 49486f61fb25722cbcf586b7f4320921d46fb38e) |
| opencv_extra (test data, sparse) | 4.12.0 (b6db059e9b80072d80d009d2ab344f8606a8e964) |
| compiler | zig 0.16.0 (clang), `-target aarch64-linux-gnu.2.28 -O3`, NEON baseline (armv8-a), no dispatch |
| runner | qemu-aarch64-static, Debian glibc 2.36 aarch64 loader |
| llvm-mca | LLVM 23 (`-mcpu=cortex-a78ae`, `cortex-a76`, `neoverse-n1`) |

* `scripts/build.sh`: the build (shared libs, core+imgproc+features2d+ts, tests and perf tests). HALs
  (carotene, KleidiCV), IPP, OpenCL, TBB, and OpenMP are off, so the kernels are OpenCV's own.
* `scripts/run.sh test|perf [gtest args]`: runs `opencv_{test,perf}_imgproc` under qemu (`LIBDIR=` selects a
  patched library directory).
* `scripts/extract.py`: cuts a kernel out of the built `.so` as re-assemblable `.s`.
* `scripts/patch.py`: writes a candidate over the kernel in a copy of the `.so`.
* `scripts/mca.py FILE.s START END`: runs llvm-mca on a loop body.
* `scripts/survey.py`: lists the kernel symbols of a function family.

**Numbers labelled llvm-mca are static estimates, not measured speed.** OpenCV tests run under qemu, so
they check correctness only.

## HAL in the default AArch64 build

A default Linux AArch64 build enables carotene (`WITH_CAROTENE`). KleidiCV is enabled on Android AArch64 only
(`WITH_KLEIDICV`). Where a HAL takes a call, OpenCV's own kernel below runs only when the HAL declines it.
The proofs are about OpenCV's own kernels.

| function | HAL entry (default Linux AArch64) |
|---|---|
| cvtColor RGB/BGR→Gray | carotene `cv_hal_cvtBGRtoGray` |
| cvtColor NV12/NV21→RGB | carotene `cv_hal_cvtTwoPlaneYUVtoBGR` |
| boxFilter | none |
| sepFilter2D | carotene `cv_hal_sepFilter` (3×3 only, `isSeparableFilter3x3Supported`) |
| Sobel | through sepFilter2D (carotene 3×3) |
| GaussianBlur | carotene `cv_hal_gaussianBlurBinomial` (3×3 with margin, 5×5) |

HAL baselines (llvm-mca, same toolchain: carotene's sources compiled with `zcxx -O3 -DCAROTENE_NEON`):

| HAL kernel | compared with | a78ae / a76 / n1 (cycles per 16 px) |
|---|---|---|
| carotene `ColFilter3x3U8_121` (GaussianBlur 3×3 vertical pass) | `vlineSmooth3N121_u8` | 6.02 / 9.02 / 9.02 |

The carotene vertical pass reads the row pass's 16-bit output (pre-scaled so that one `sqrshrun #4` ends it), not 8-bit
rows. Its arithmetic differs from OpenCV's (rounding of the two passes), so it is a speed baseline only.

## Results

| function | kernel | HAL | llvm-mca orig → cand (a78ae / a76 / n1) | proof | OpenCV tests |
|---|---|---|---|---|---|
| GaussianBlur 3×3 8U (vertical pass) | `vlineSmooth3N121<uint8_t, ufixedpoint16>` | carotene (3×3 with margin) | 10.69 → 6.02 / 15.02 → 11.02 / 15.02 → 11.02 cyc/iter (16 px) | in progress | 101/101 `*Gauss*:*Smooth*:*Blur*` (same as baseline) |

## Color and filters (F)

### GaussianBlur 3×3, vertical pass: `vlineSmooth3N121_u8`

The original widens to 32 bits and computes `sat8((a + 2b + c + 512) >> 10)` per lane (18 vector ops per 16
pixels). The rewrite stays in 16-bit lanes: `uqrshrn #8(uhadd(uhadd(a, c), b))` (6 vector ops). The two are
equal because nested halving floors compose (`⌊(⌊(a+c)/2⌋ + b)/2⌋ = ⌊(a+2b+c)/4⌋`), and both saturate to 255.

* Validation: exhaustive lane identity (all 2^33 inputs); a differential harness against the re-assembled
  original (`harness/vline3.c`, 200k runs); the patched `.so` passes the OpenCV tests. A trap patch confirmed
  that the tests reach the kernel.
* Proof: the certificate binds the loop cut's registers, with the row-pointer array (`x0`), the destination
  (`x3`), and the width (`x4`) shared between the sides. The path checker leaves one goal per lane: the
  lane identity over the loaded 16-bit values. `goal_unfold; bv_decide` closes those goals.

### Blockers and framework changes

* By-element integer multiply (`mul/mla/mls/umull/smlal… v.h[i]`) was missing from the trusted Arm model. It
  was added as an AArch64 extension with a relational lane layer, tested against QEMU and the LLVM decoder.
  It is needed by RGB2Gray, Sobel/sepFilter rows and columns, and the boxFilter column sum.
* Hand-supplied goals on AArch64, as on RV64: a lane equality the path checker cannot normalise is left as a
  goal (`--lemmas`, `goal_unfold; bv_decide`).
* Still open: `ld2/ld3/ld4/st2` lanes (cvtColor, boxFilter row sum), `tbl`, and vector registers across loop
  cuts (vlineSmooth5N14641).

## Other candidates in `candidates/`

| Kernel | State |
|---|---|
| `PyrDownVecV_u8` (pyrDown, vertical pass) | tests pass; proof not finished |
| `cornerScore16` (FAST corner score) | tests pass; proof not finished |
| `wip/RemapVec_8u.loop` (remap, inner loop) | sketch: llvm-mca only, not checked for equivalence |
