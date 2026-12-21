# Error-bounded stereo experiments

Second-round local pilot, same pinned OpenCV 4.12.0 and hardware as the [exact experiment](../EXPERIMENTS.md). Three opt-in experiments cover reduced-precision normalized aggregation, subpixel interpolation and canonical-Q reprojection. The default library remains unchanged. Native measurements use EPYC 9R14; AArch64 binaries use Cortex-A76 NEON at `-O3`, executed under QEMU. No physical Pi 5 timing is available.

## Reprojection — complete measured slice

For illustrative Q, XYZ = `(x-cx,y-cy,1000)/(10d)` with disparity `d = d16/16`. A specialized double row kernel and float row kernel share one reciprocal across XYZ. Numerators and denominators are exactly representable in binary32. The wrapper checks `16 <= d16 <= 4096` and excludes the global minimum disparity, then uses the double computation for excluded pixels, including OpenCV's missing-value convention. General Q matrices require a separate derivation. Round-to-nearest and FPCR=0 are assumed.

Median milliseconds on 2592×1944 shift, four matcher threads. Reprojection includes CV_16S conversion in baseline, minimum scan, guards, and all output writes in specialized paths. No image acquisition, rectification or serialization.

| Environment | D | Matcher | OpenCV projection | Specialized double | Specialized float | Total baseline → float |
|---|---:|---:|---:|---:|---:|---:|
| EPYC | 64 | 128.95 | 22.43 | 14.23 | 14.12 | 151.38 → 143.07 |
| EPYC | 128 | 203.10 | 22.37 | 13.99 | 13.53 | 225.47 → 216.63 |
| EPYC | 256 | 377.55 | 22.01 | 14.19 | 13.49 | 399.56 → 391.04 |
| QEMU | 64 | 2052.45 | 1361.76 | 398.49 | 224.89 | 3414.21 → 2277.34 |
| QEMU | 128 | 3371.22 | 1357.57 | 404.46 | 231.45 | 4728.79 → 3602.67 |
| QEMU | 256 | 6134.56 | 1362.83 | 417.17 | 244.43 | 7497.39 → 6378.99 |

The native projection gain is 1.6× against OpenCV, primarily from specialization. QEMU projection gain is 5.6–6.1×, including 1.7–1.8× from float versus double specialization. QEMU emulation costs differ substantially from hardware. The actual four-lane checked block was separately called across all pixels for each coordinate. It matched the fast row kernel value-for-value on shift tests at all three D on both environments; QEMU block timing was 405–429 ms. This block does three independent reciprocal computations per group of four, whereas the fast row kernel shares one across coordinates.

For all synthetic and representative tests the specialized double finite outputs matched OpenCV exactly and nonfinite classifications matched. Float maximum observed XYZ error was 0.000015259 units, relative error at most about 1.2e-7, with unchanged nonfinite classifications. Raw per-component MAE/p99/max and depth metrics are in `results/`. For a 1280×800 unrectified OpenCV extra fisheye stereo JPEG pair, D128, native projection 5.66→4.57 ms, XYZ max error 7.63e-6. This pair is a stress input without depth ground truth.

### Proof

- Actual ELF `project.so` SHA-256 `2c8351cc7111ed8ce0b9c83f48c9e85e09e4ff888035ab0a0b6a7659a6144f79`. NoCompiler `equiv prove` passed for `project4_div32` versus `project4_approx` and `coordinate_div32` versus `coordinate32`, with finite inputs |n|≤1296, 10≤w≤2560, per-coordinate absolute tolerance 0.0001, other observed memory exact. These are partial equivalence certificates for completed runs, with native decision/compiler axioms listed in the JSON. They compare binary32 direct division to reciprocal multiplication. The direct mixed-precision ELF comparison was rejected by the current inference/checker, receipt `proof-scalar.json`.
- `ProjectionBounds.lean` separately proves `projection_precision_bound` using the actual IEEE FP operations, including binary32→binary64 conversion, double division/multiplication and binary32 narrowing, against float division/multiplication. It gives a uniform absolute bound 0.0001 for finite inputs in the same interval. This operation-level theorem is independent of ELF binding. The generic `Diff.recipCongr` compares same-precision quotient/reciprocal expressions with a shared denominator, while the benchmark-local theorem covers both conversions and the two precisions over this specific input range. An attempt on the actual `project_row64`/`project_row32` ELF symbols with a bounded trip count of 2592, multiple of four, and finite inputs satisfying the same ranges was rejected by loop inference (zero cuts found). The map-loop contract also models one output element per input element, whereas this kernel stores three interleaved coordinates per pixel. The generic CLI loop inference remains open. The decoded row proof below uses the same IEEE semantics directly.
- The measured mixed-precision row symbols are covered by a conditional decoded-execution proof. `RowELF.lean` contains every word of `project_row64` (248 bytes, 0x10590) and `project_row32` (168 bytes, 0x10690). `verify_row_bytes.py` checks the ELF symbol addresses, sizes, executable mapping and every byte. Lean checks that the vector and scalar iterations are exactly the corresponding slices of these words. `RowLanes`, `RowBody`, `RowStore`, `RowVector`, `RowScalar`, `RowScalarStore`, and `RowScalarBlock` prove the decoded arithmetic, loads and interleaved XYZ stores, including both FP64-to-FP32 paths and FP32 reciprocal sharing. The coordinate error is at most 0.0001 units for finite binary32 numerators in [-1296,1296] and denominators in [10,2560].
- `RowProgress` proves the decoded stores, pointer increments, counters and branches. `RowLoops.vector_phase_equiv` proves every coordinate of any admitted number of four-pixel groups, and `scalar_phase_equiv` does the same for single-pixel tails. Both prove termination at the measured phase exits, zero counters, unchanged status, preservation of V0/V1/V2 within the phase, and exact preservation of memory outside the phase's contiguous output footprint. `RowInvariant.vector_preserved_regs` proves preservation of every integer register except X10/X11/X12/X13 through the vector phase. `RowSetup` separately proves the signed nonpositive count guard, positive entry dispatch and memory preservation, FP widening and count copy, vector and tail setup pointers, and post-vector comparison/branch. `RowCompose.decoded_row` combines the actual entry, vector, transition and scalar word sequences for `count/4` groups and `count%4` pixels, with output addresses `X2+4*j` for all `j<3*count`. `decoded_row_exit` proves the final PC reaches the appropriate RET address, given the phase-head obligations and the preserved-count equality for zero remainder. `row_outside` composes phase memory frames when both phase summaries are available.
- The conditional row theorem assumes `count<2^31`, entry/transition head PCs, exact phase counters and output bases, and `Admitted` at all reached head states. `Admitted` requires readable input bytes, writable output bytes, equal corresponding X/W inputs, matching output pointers, exact reciprocal-one constants and related Y/Z values, and the finite input ranges. The phase induction proves progress and preservation of earlier output values, including modular-address non-overlap of output blocks. A caller must establish that initial separate input/output arrays and permissions imply these head invariants and that the signed ABI count and entry pointer contracts establish all setup hypotheses. The benchmark guard/fallback and arbitrary caller memory/aliasing remain outside the proof. The model uses the FPCR=0 RNE semantics. FPSR flags and scratch SIMD/GPR values may differ and have no cross-machine equivalence requirement. The result is a theorem of sequential decoded word execution up to RET, conditional on the contracts, with no theorem linking arbitrary fetched execution or the ABI return to this evaluator. The Lean axiom audit reports the standard axioms and native bitvector-decision axioms for the scalar lane insertion and subtraction identities. No `sorry` is used in the row modules.
- `RowNegative.mixed_precision_tight_counterexample` checks the in-range numerator 1000, denominator 11: FP64 then narrow and FP32 produce adjacent binary32 results, differing by 1/131072 units, so a tolerance of 10^-9 is false. Replay also mutates one byte in the FP64 vector FDIV in a temporary copy of the ELF and requires rejection by the byte audit. The existing checker regression rejects the tighter tolerance independently.
- AArch64 vector FDIV was added to the trusted evaluator, relational symbolic executor and coverage theorem, with scalar lane semantics and FPSR flag union. QEMU oracle test passed 2120 cases (530 instruction forms × 4 states), including FDIV forms, and 222 FCVT cases. Existing approximation analysis and certificate checking are reused. The checked-in `Tests.Rel.A64ApproxVectorDivision` regression also passed; both ELF certificate scripts replayed successfully. The added integer and reciprocal theorems use kernel-checked arithmetic, including IEEE rounding lemmas.

### Exact canonical-Q proof review (in progress)

The reference is the pinned AArch64 `libopencv_calib3d.so.4.12.0` (SHA-256 `dc2ce81bd85d051241545fbd77862e6a016b5888159a07e2bd239adc43b67733`). `CanonicalELF.lean` records the measured 43-word scalar and 53-word vector loops at 0x1581c0 and 0x15838c. The byte audit checks both slices and the whole ELF digest, and rejects a mutated scalar FDIV. The scalar proof derives the homogeneous dot products and the post-dot-product narrow/widen/reciprocal-multiply sequence from the actual decoded instructions. `CanonicalFast` proves the exact coordinate expression of every measured FP64 vector and scalar store using the existing Row machine proofs. `CanonicalMath` proves that the reference and specialized arithmetic agree after exact input conversion, including the two multiplication orders under the stated non-NaN conditions. A finite native Lean decision checks all 65,536 signed-short denominator encodings and classifies the reciprocal as finite or positive infinity. `CanonicalMinimum` proves that the ordered comparison to FLT_EPSILON distinguishes equal and unequal values separated by at least 1/16, and separately checks the exact converted disparity grid. `CanonicalDot` simplifies the canonical Q dot products using IEEE FMA, including positive-zero accumulators. `CanonicalAxis.axis_exact` exhaustively checks the width/pixel domain up to 2592, which includes the height domain and signed zero at the center.

`CanonicalInput` combines the exact converted indices, canonical dot products and the minimum test for every signed-short pair. `CanonicalPixel.pixel_exact` proves bit equality of the source-level standard and fast pixel for all source disparities and minimum values under the dimension limits, including the actual admission/fallback branch, zero-denominator default NaNs, signed zero and the Z=10000 sentinel. `CanonicalFrame` lifts that result to all frame coordinates and proves that a signed minimum is also a minimum of the converted disparity values. The arithmetic proofs assume FPCR=0.

`measured_row_pipeline_exact` in `CanonicalRowExact.lean` (namespace `StereoApprox.Canonical`) composes the decoded standard vector and scalar row loops, specialized FP64 vector and scalar row loops, and decoded caller fallback. It proves equality of every output XYZ word and preservation of bytes outside each output row. The theorem assumes the reached loop heads satisfy the stated register, input, memory, pointer and control contracts. The fallback's pre-existing output values follow from the specialized row proof. The scalar conversion arithmetic, scalar/vector minimum selection, fallback range and minimum branches, and fallback replacement stores have separate decoded proofs. The full caller preparation, conversion and minimum-reduction loops, initial entry and outer frame transitions still require proof to derive all reached-head contracts from the original pipeline entry.

The scalar caller arithmetic cut at 0x1028ca4–0x1028cc0 is proved by `caller_w_arithmetic` in `CanonicalCallerW.lean`. Given the sign-extended short in W10, exact minimum in D0, scale in S9, placeholder in S10 and range limit in W20, the eight decoded instructions select exactly `fastPreW` for every signed short and minimum. The composed theorem `caller_w_stored` covers the preceding LDRSH and subsequent STR, derives the stored denominator from signed-short memory and proves the input/output pointer increments, exact memory update and status preservation. The theorem `caller_w_iteration` composes the complete 12-word scalar loop body, including count decrement and the exit/back-edge branch. `CanonicalCallerWLoop.w_loop_exact` (namespace `StereoApprox.Canonical`) derives all remaining scalar denominator words from a single entry contract with readable signed-short input, writable output, byte separation, count and constant registers. It proves invariant preservation, exact exit PC and zero counter, status preservation, and the outside-output byte frame. The vector denominator path, entry dispatch and fetched execution connection remain open.

The remaining single-entry obligations for `measured_row_pipeline_exact` are:

- Derive `StandardVectorAdmitted` and `StandardScalarAdmitted` from the reference caller, converted source row, Q, global minimum, permissions and initial row geometry. Establish that the actual vector exit reaches the scalar setup with the memory and output-base equalities `hm` and `hb`.
- Derive `FastVectorAdmitted` and `FastScalarAdmitted` from the prepared X/W arrays, Y/Z arguments and actual row-kernel entry. Establish the phase transition equalities `fm` and `fb`, then link the kernel return and caller fallback setup to `bm` and `bb`.
- Replace the recursive `FallbackInputsAdmitted` hypothesis with an inductive invariant from one fallback entry. For pixel i, X10 must advance by 2*i, X11 by 4*i, X9 by 12*i and X8 must equal width-i. Preserve D0/D1/D13/D14, X21 and W25, input bytes and read/write permissions across the replacement stores using separation of source, coordinate and output arrays. The existing `fallback_step` proves output progress and count/PC, but does not yet export the full register and permission frame needed for this induction.
- Relate each decoded `execWords` slice and conditional phase transition to actual fetched instruction Step/Reach under loaded code, executable permissions, running status and code/data separation. Compose the call/return and outer row loops, with stride and disjoint output-row bounds, and establish the default FPCR contract at entry. The current theorem uses sequential decoded execution and conditional reached-head admission.

The replay binds measured AArch64 instruction slices in four ELFs and rejects a mutated byte in each. The standalone `exact_projection_check.cpp` compares the actual OpenCV pipeline and specialized caller, including every signed-short value, odd/even row widths, zero denominators, negative values, positive minima and all-invalid inputs. AArch64/QEMU observed zero mismatches among 14,850,558 output components. The decoded floating-point semantics oracle suite passed 3,022 cases with zero disagreements. The replay prints the theorem's axiom dependencies, including native and bitvector decision procedures.

```sh
./prove_canonical.sh <measured-calib3d.so> <measured-project.so> <measured-bench> <measured-core.so>
```

Measured ELF SHA-256 identities:

| ELF | SHA-256 |
|---|---|
| calib3d | `dc2ce81bd85d051241545fbd77862e6a016b5888159a07e2bd239adc43b67733` |
| project | `2c8351cc7111ed8ce0b9c83f48c9e85e09e4ff888035ab0a0b6a7659a6144f79` |
| bench | `c8a9477cfde80e4f20aea99e8a5d61ab6bf519b02c1dddb98f48bf6c7b0357b4` |
| core | `15e972173675ba589ae49ee8ac83355c8f8b8535ed05e945b8b9fdb6b0b7979e` |

## Subpixel bucket interpolation

An actual rebuilt calib3d shared library adds opt-in `NC_STEREO_SUBPIXEL_BUCKET=1` for SGBM_3WAY, minD=0, D=64/128/256, speckle disabled. The original interpolation divides a signed numerator by twice the positive curvature. For a center minimum the exact truncated correction lies in [-8,8] fixed-point units. Replace positive/negative corrections by +4/-4 and preserve zero, using comparisons; fall back to exact division when the center is not a minimum. The original integer winner and uniqueness tests precede this change. `SubpixelBounds.lean` proves via `subpixel_bucket` that the correction error ≤4 units (0.25 pixel), sign and zero preserved. `subpixel_floor_ceil` proves integer floor/ceil unchanged, preserving the left-right consistency checks under these conditions. `median9_within` proves the median's nonexpansiveness for pointwise perturbation; invalid -16 stays distinguishable from all valid disparities. Speckle filtering is excluded because connectivity may change. These are arithmetic/algorithmic lemmas, not a full machine-level proof of OpenCV.

| D | Native baseline → bucket matcher ms | QEMU baseline → bucket matcher ms | Synthetic disparity MAE px | Max px |
|---:|---:|---:|---:|---:|
|64|129.45 → 130.22|1862.85 → 1828.35|0.013379|0.25|
|128|203.98 → 206.11|3374.55 → 3331.70|0.027134|0.25|
|256|387.30 → 386.65|7175.95 → 6111.80|0.054563|0.25|

Two repetitions per configuration, slant scene. Native benefit is negligible; QEMU D256 baseline was unusually slow compared with the projection run (~6328 ms), so the apparent 15% gain is inconclusive. All tested invalid masks match, and p99 disparity error 0.1875 px on synthetic examples. On the representative pair D128 MAE 0.076345 px, p99/max 0.25 px, zero invalid differences. Default-disabled disparity dump matches the original byte-for-byte on representative D128. No customer deployment claim.

## Quantized min-plus path prototype

`path.cpp` implements a standalone one-path normalized SGM scan, using 16-bit exact versus 8-bit quantized costs with explicit 8/16-lane NEON. Unary proxy `4*abs(left-right)` lies in [0,1020]; scale 8, P1=200, P2=800 and floor quantization. The normalized recurrence is `L=C+min(prev[d],prev[d-1]+P1,prev[d+1]+P1,m+P2)-m`, `m=min(prev)`. Exact lanes are bounded by C+P2, quantized lanes by 127+100=227; saturated neighbor addition is safe under the cap. `PathLanes.lean` proves the bitvector saturation/widening identity. This proxy omits BT, multiple paths and the real uniqueness/LRC stages.

| D | EPYC exact / quantized / conversion ms | QEMU exact / quantized / conversion ms | Certified winners | Max disparity change px |
|---:|---:|---:|---:|---:|
|64|72.6 / 88.2 / 173.1|1688 / 1018 / 160|197287 / 4914432|57|
|128|118.6 / 134.9 / 337.6|3000 / 1653 / 312|196262 / 4790016|123|
|256|207.4 / 219.7 / 641.5|5408 / 2824 / 587|195975 / 4541184|249|

Conversion is timed separately; unary generation, output audit, and certificate evaluation are outside recurrence timings. QEMU recurrence plus conversion improves 1.43–1.59×, native regresses. The path stores intermediate output for auditing. Fusing conversion into BT and implementing the real multi-path recurrence would be required before application speed or quality claims. Observed cost errors max 32/36/36; 370/631/913 winners changed, p99 disparity change zero, but rare large errors. Zero bound violations or incorrect certified winners on any test.

`IntegerBounds.lean` proves the normalized range and uniform absolute error ≤P2+7, and a sharper recurrence based on the spread of previous path error. The corrected current cost adds the original unary residual; pairwise corrected error spread is bounded by the previous spread. Update spread by residual max−min, capped at 2(P2+7). A strict corrected winner margin greater than the previous spread, or unary margin greater than P2, certifies the same unique winner. `winner` proves the general strict 2E margin rule; `sum3` bounds three path sums given individual error bounds. Equal/near-equal costs may change argmin arbitrarily, and uniqueness thresholds require their own margins. The emitted optional `PATH_CERT_MASK` marks uncertainty; roughly 96% were uncertain using these conservative contracts. Exact evaluation of a path prefix or full path is required for fallback because the recurrence is stateful. No real SGBM integer/vector approximate machine-code theorem was obtained; same-state floating-point contracts do not capture the different memory representations and recurrence invariants.

## Depth and customer implications

`depth_error` in Lean proves for Z=B/d, both d,d'≥m>0, |d-d'|≤δ, that |Z-Z'|≤|B|δ/m². With B=focal length × baseline in customer units, a 0.25 px perturbation may be substantial at long range. Relative error against Z is ≤δ/m. At 10 px it is at most 2.5%, at 50 px at most 0.5%, assuming both disparities exceed those minima. For illustrative B=100, 10 px gives ≤0.25 units, 50 px ≤0.01 units; add the canonical projection rounding bound 0.0001 where admitted. Real pair includes 84,416 valid pairs with either d<1 and therefore outside the stated depth contract. No depth guarantee follows for uncertain path winners or invalid pixels. Calibration, rectification, representative error tolerance, range/validity mask and actual target profiling are required. Native D64 matcher alone is ~129 ms; even eliminating projection cannot reach the 100 ms goal on this host configuration. Customer CPU and full pipeline timing remain unknown.

## Reproduction

From this directory, after the parent OpenCV builds, set `STEREO_WORK` to their common build root, `OPENCV_SOURCE` to the pinned source, `SYSROOT` to the AArch64 glibc sysroot and `NOCOMPILER` to a CLI built from the current tree. Use `NATIVE_AARCH64=1` on actual AArch64 hardware. The measured runs used seed 123, four matcher threads, one warmup, three host and two QEMU repetitions for main projection, two for bucket. `build.sh` compiles with `-fno-fast-math -ffp-contract=off`.

```sh
./build.sh host
./build.sh aarch64
./run.sh host projection
./run.sh aarch64 projection
STEREO_PROOF_BLOCK=1 SCENES=shift ./run.sh aarch64 projection
./run.sh host path
./run.sh aarch64 path
for arch in host aarch64; do
  python3 build_subpixel.py "$STEREO_WORK/$arch" "$OPENCV_SOURCE" "$STEREO_WORK/approx/$arch/subpixel"
  ./run.sh "$arch" subpixel
done
./prove.sh
# Mixed-precision decoded row proof and read-only ELF byte audit:
./prove_row.sh "$STEREO_WORK/approx/aarch64/project.so"
# From repository root:
NOCOMPILER_REQUIRE_ORACLES=1 cargo test --locked -p nocompiler-typed --test a64_vfp -- --nocapture
```

Representative data comes from OpenCV extra `testdata/cv/cameracalibration/fisheye/calib-3_stereo_from_JY/{left,right}/stereo_pair_000.jpg`, converted to grayscale raw using Pillow `Image.open(path).convert('L').tobytes()`. Run `bench 1280 800 128 4 2 123 raw left.raw right.raw` with the same library selection and dump environment as `run.sh`. `compare_disparity.py` checks all pixels, invalid classification and error histogram. Path CSV columns are width,height,D,exact_ms,quantized_ms,conversion_ms,pixels,changed,sum_abs_disp,max_disp,max_cost,bound_violations,certified,wrong_cert,uncertain,unary_cert,spread_cert,p99_disp. Projection timing rows are scene,width,height,D,threads,reps,seed,iteration,matcher_ms,OpenCV_ms,double_ms,float_ms,fallback_count[,proof_block_ms]; error rows contain invalid count then XYZ, Z, exact-reference groups, each MAE,p99,max,max_relative,nonfinite_count,nonfinite_mismatch. `results/subpixel.csv` is ordered host then AArch64, each D baseline then bucket; representative file baseline, disabled, bucket. Proof JSONs record exact assumptions, status and ELF identity. Raw timing data omit warmups and include run-to-run variation.
