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
| 8-bit path aggregation | 1.43–1.59× faster in QEMU, including conversion | Recurrence error bounds and conditional winner stability |
| Subpixel interpolation | Negligible native speedup | Arithmetic error ≤0.25 px |
| Specialized FP32 3D reprojection | 1.6× faster on EPYC, 5.6–6.1× in QEMU | Conditional coordinate error ≤0.0001 units at IEEE-operation level, plus ELF-bound FP32 approximation certificates |

The lower-width path experiment is a single-path prototype. Over 99.97% of tested disparity winners match, with rare errors of up to 249 px. Conservative certificates establish the same winner for roughly 4% of candidates. Integration into full SGBM and better disparity guarantees remain open.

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
- Full-loop machine-code proofs for the larger aggregation and mixed-precision reprojection variants remain open.

## Details and reproduction

- [Exact optimization experiments, profiles, measurements and reproduction commands](EXPERIMENTS.md)
- [Error-bounded optimization experiments and proof conditions](approx/README.md)
- [Exact proof certificates](certs/) and [raw results](results/)
- [Approximate optimization results and certificates](approx/results/)
