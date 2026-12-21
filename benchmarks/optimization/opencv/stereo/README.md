# CPU stereo vision optimization (AArch64)

An OpenCV 4.12.0 pilot targeting 5 MP stereo-to-3D processing on a small CPU board such as Raspberry Pi 5 (Cortex-A76). The latency goal is 100 ms, compared with a customer-reported CPU latency of 700 ms.

## Pipeline and bottlenecks

```mermaid
flowchart TD
    A[Left and right images] --> B[Rectification and preprocessing]
    B --> C[Matching cost]
    C --> D[SGM path aggregation]
    D --> E[Disparity selection and subpixel interpolation]
    E --> F[Disparity filtering]
    F --> G[3D reprojection]
    G --> H[Point cloud]
```

Path aggregation accounts for approximately **58% of disparity computation** in the native SGBM 3WAY profile. BT matching cost accounts for 18% and raw matching cost for 13%.

## Results

| Optimization | Result | Verification |
| --- | --- | --- |
| BT matching cost | 3.3% fewer guest instruction slots | Lane identities and differential tests |
| Left/top and right path aggregation | 2.5% and 5.5% fewer guest instruction slots | Differential tests and exact scheduling-slice proofs |
| StereoBM SAD update | 10–13% lower QEMU disparity latency in the first run, mixed repeat results | Byte-identical tested outputs and lane identity |
| 8-bit single-path prototype | 1.43–1.59× faster in QEMU, including conversion | Recurrence error bounds and conditional winner stability |
| Subpixel interpolation | Negligible native speedup | Arithmetic error ≤0.25 px |
| Specialized FP32 3D reprojection | 1.6× faster on EPYC, 5.6–6.1× in QEMU | Conditional coordinate error ≤0.0001 units at IEEE-operation level, plus ELF-bound FP32 approximation certificates |

The initial lower-width path experiment used a single-path prototype. Over 99.97% of tested disparity winners match, with rare errors of up to 249 px. Conservative certificates establish the same winner for roughly 4% of candidates. The [integrated 3WAY experiment](integrated/README.md) now measures a real three-direction byte-state implementation. Its cost range is bounded, and rare large disparity changes still require a stronger output contract.

## Reviewed full-frame QEMU results

Actual Cortex-A76 NEON binaries, 2592×1944, four threads, 60 interleaved timed trials with loaded ELF path, executable mapping and SHA-256 validation. Ratios compare against unmodified OpenCV in the same matcher and measurement matrix.

| Pipeline | D=64 | D=128 | D=256 |
| --- | ---: | ---: | ---: |
| 3WAY canonical FP64 specialization | 1.38× | 1.37× | 1.28× |
| 3WAY canonical FP32 specialization | 1.52× | 1.29× | 1.32× |
| 3WAY schedule-only patches + FP32 (exact disparity) | 1.58× | 1.41× | 1.39× |
| 3WAY patches + bucket + FP32 projection | 1.51× | 1.33× | 1.28× |
| 3WAY padded byte aggregation + patches + bucket + FP32 | 1.59× | 1.46× | 1.42× |
| 3WAY fused unary byte aggregation + FP32 (exact subpixel) | 1.66× | 1.47× | 1.43× |
| StereoBM SAD patch + FP32 projection (vs unmodified BM) | 2.10× | 1.81× | 1.53× |

Projection provides most of the gain. Canonical FP64 specialization is exact on the tested outputs, and FP32 reduces projection time another 1.71–1.77× with exact disparity and a bounded coordinate error. The experimental byte aggregation has a three-path cost error bound of 2445 under its restricted grayscale contract; synthetic tests expose rare large disparity deviations, and the preceding representative-image stress test changes 8.22–8.93% of validity classifications. The [review report](integrated/REVIEW.md) includes all measurements, fail-closed regression checks, the new fused-cost cases and the proof scope. QEMU speedups do not establish Pi 5 performance.

## Full-frame baseline

Native AMD EPYC 9R14, 2592 × 1944 grayscale images, four OpenCV threads. Median disparity and 3D reprojection time combined, in milliseconds.

| Matcher | D=64 | D=128 | D=256 |
| --- | ---: | ---: | ---: |
| SGBM | 726 | 1,198 | 2,356 |
| SGBM 3WAY | 150 | 226 | 416 |
| StereoBM | 84 | 116 | 176 |

Specialized FP32 reprojection reduced a separate native 3WAY D=64 run from 151.4 to 143.1 ms. The 100 ms target on Raspberry Pi 5 remains unverified. AArch64 timings are QEMU emulation results, and the matcher variants produce different disparities.

## Formal verification

- Six exact machine-code slices have ELF-bound partial-equivalence results and kernel-only Lean proofs.
- Scalar and four-lane SIMD FP32 reciprocal multiplication have ELF-bound approximation certificates under the stated input contracts.
- NoCompiler now supports AArch64 vector FDIV, with 2,120 floating-point oracle cases passing. New integer recurrence and IEEE rounding bounds are proved in Lean.
- Integrated experiments replayed ten ELF-bound exact region proofs, two FP32 approximation proofs and new integer/actual instruction-lane bounds. The conditional winner audit found zero wrong certificates but certified fewer than 0.05% of candidates.
- The [core proof review](approx/CORE_PROOF_REVIEW.md) proves conditional decoded-ELF loop equivalence for both StereoBM short-SAD clones, including writeback and branch control, and adds sound UABD lifting with 192 focused QEMU oracle cases. Caller invariant, exit scratch liveness and Step/Reach linkage remain open; full aggregation machine proofs remain open.
- The measured FP64-to-FP32 reprojection row symbols have a conditional decoded-execution proof of the 0.0001 absolute XYZ coordinate bound, including vector groups and scalar tails. The caller invariant and fetched-execution/ABI-return linkage remain open.
- Canonical FP64 specialization has conditional exact XYZ bit equality for the measured AArch64 row paths, including fetched row execution from the geometry entry, denominator preparation and fallback. Whole-frame entry, reference conversion/minimum-scan linkage and outer-loop invariants remain open. See [exact canonical-Q proof scope](approx/README.md#exact-canonical-q-proof-review-in-progress).

## Details and reproduction

- [Exact optimization experiments, profiles, measurements and reproduction commands](EXPERIMENTS.md)
- [Error-bounded optimization experiments and proof conditions](approx/README.md)
- [Exact proof certificates](certs/) and [raw results](results/)
- [Approximate optimization results and certificates](approx/results/)
- [Integrated 3WAY/BM experiments, accuracy and reproduction](integrated/README.md) and [results](integrated/results/)
- [Reviewed identity-verified integration](integrated/REVIEW.md)
