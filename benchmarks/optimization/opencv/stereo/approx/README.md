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
- Benchmark-side [`ProjectionBounds.lean`](ProjectionBounds.lean) separately proves `StereoApprox.projection_precision_bound` using the actual IEEE FP operations, including binary32→binary64 conversion, double division/multiplication and binary32 narrowing, against float division/multiplication. It gives a uniform absolute bound 0.0001 for finite inputs in the same interval. The operation-level theorem is independent of ELF binding. The local arithmetic helper reuses the existing rounding semantics; the core checker already has `Diff.recipCongr` for same-precision direct division versus reciprocal multiplication. No duplicate application-specific checker rule is added. The actual project_row64/project_row32 attempt with a bounded trip count of 2592 and a four-pixel multiple was rejected by loop inference (zero cuts found). The map-loop contract models one output element per input, whereas the kernel stores three interleaved coordinates. The whole row-loop proof remains open.
- AArch64 vector FDIV was added to the trusted evaluator, relational symbolic executor and coverage theorem, with scalar lane semantics and FPSR flag union. QEMU oracle test passed 2120 cases (530 instruction forms × 4 states), including FDIV forms, and 222 FCVT cases. Existing approximation analysis and certificate checking are reused. The checked-in `Tests.Rel.A64ApproxVectorDivision` regression also passed; both ELF certificate scripts replayed successfully. The generic integer bounds and benchmark-local reciprocal theorems use kernel-checked arithmetic, including IEEE rounding lemmas.

## Subpixel bucket interpolation

An actual rebuilt calib3d shared library adds opt-in `NC_STEREO_SUBPIXEL_BUCKET=1` for SGBM_3WAY, minD=0, D=64/128/256, speckle disabled. The original interpolation divides a signed numerator by twice the positive curvature. For a center minimum the exact truncated correction lies in [-8,8] fixed-point units. Replace positive/negative corrections by +4/-4 and preserve zero, using comparisons; fall back to exact division when the center is not a minimum. The original integer winner and uniqueness tests precede this change. Benchmark-side [`SubpixelBounds.lean`](SubpixelBounds.lean) proves with `subpixel_bucket` correction error ≤4 units (0.25 pixel), sign and zero preserved. `subpixel_floor_ceil` proves integer floor/ceil unchanged, preserving the left-right consistency checks under these conditions. `median9_within` proves the median's nonexpansiveness for pointwise perturbation; invalid -16 stays distinguishable from all valid disparities. Speckle filtering is excluded because connectivity may change. These are arithmetic/algorithmic lemmas, not a full machine-level proof of OpenCV.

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

`StereoApprox.depth_error` in the benchmark-side module proves for Z=B/d, both d,d'≥m>0, |d-d'|≤δ, that |Z-Z'|≤|B|δ/m². With B=focal length × baseline in customer units, a 0.25 px perturbation may be substantial at long range. Relative error against Z is ≤δ/m. At 10 px it is at most 2.5%, at 50 px at most 0.5%, assuming both disparities exceed those minima. For illustrative B=100, 10 px gives ≤0.25 units, 50 px ≤0.01 units; add the canonical projection rounding bound 0.0001 where admitted. Real pair includes 84,416 valid pairs with either d<1 and therefore outside the stated depth contract. No depth guarantee follows for uncertain path winners or invalid pixels. Calibration, rectification, representative error tolerance, range/validity mask and actual target profiling are required. Native D64 matcher alone is ~129 ms; even eliminating projection cannot reach the 100 ms goal on this host configuration. Customer CPU and full pipeline timing remain unknown.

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
# From repository root:
NOCOMPILER_REQUIRE_ORACLES=1 cargo test --locked -p nocompiler-typed --test a64_vfp -- --nocapture
```

Representative data comes from OpenCV extra `testdata/cv/cameracalibration/fisheye/calib-3_stereo_from_JY/{left,right}/stereo_pair_000.jpg`, converted to grayscale raw using Pillow `Image.open(path).convert('L').tobytes()`. Run `bench 1280 800 128 4 2 123 raw left.raw right.raw` with the same library selection and dump environment as `run.sh`. `compare_disparity.py` checks all pixels, invalid classification and error histogram. Path CSV columns are width,height,D,exact_ms,quantized_ms,conversion_ms,pixels,changed,sum_abs_disp,max_disp,max_cost,bound_violations,certified,wrong_cert,uncertain,unary_cert,spread_cert,p99_disp. Projection timing rows are scene,width,height,D,threads,reps,seed,iteration,matcher_ms,OpenCV_ms,double_ms,float_ms,fallback_count[,proof_block_ms]; error rows contain invalid count then XYZ, Z, exact-reference groups, each MAE,p99,max,max_relative,nonfinite_count,nonfinite_mismatch. `results/subpixel.csv` is ordered host then AArch64, each D baseline then bucket; representative file baseline, disabled, bucket. Proof JSONs record exact assumptions, status and ELF identity. Raw timing data omit warmups and include run-to-run variation.
