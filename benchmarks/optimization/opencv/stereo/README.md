# CPU stereo vision optimization (AArch64)

## Application and pipeline

The motivating open-source reference is [ros2_inference_stereo](https://github.com/slgrobotics/ros2_inference_stereo), a Raspberry Pi 5 ROS 2 perception node using OpenCV StereoSGBM, sparse depth extraction, point-cloud publishing and a separate object detection loop. This pilot isolates OpenCV's disparity estimation and 3D reprojection at a higher, 5 MP resolution. Camera capture, rectification, ROS publishing and YOLO inference are outside the measured stages.

```mermaid
flowchart LR
    A[Stereo images] --> B[Rectification]
    B --> C[Matching cost]
    C --> D[Path aggregation]
    D --> E[Disparity selection and filtering]
    E --> F[3D reprojection]
    F --> G[Point cloud]
```

Path aggregation accounts for approximately 58% of native SGBM 3WAY disparity computation. BT matching cost accounts for 18%, and raw matching cost for 13%. StereoBM uses a different, local block-matching algorithm and is evaluated against its own baseline.

## Results

**Up to 1.38× full-frame speedup with exact FP64 specialization, 1.66× with approximate SGBM, and 2.10× with approximate StereoBM.**

Measured on 5 MP (2592 × 1944) images, four OpenCV threads, using Cortex-A76 AArch64 binaries under QEMU. Each speedup is relative to the original OpenCV 4.12.0 implementation of the same matcher and disparity range (D).

| Accuracy | Pipeline | D=64 | D=128 | D=256 | Maximum observed error | Proved error guarantee |
| --- | --- | ---: | ---: | ---: | --- | --- |
| Exact | SGBM 3WAY + specialized FP64 projection | **1.38×** | **1.37×** | **1.28×** | 0 px disparity; 0 XYZ (bit-identical) | Conditional exact row equivalence |
| Approximate | SGBM 3WAY + scheduling patches + FP32 projection | 1.58× | 1.41× | 1.39× | 0 px disparity; 0.00001526 XYZ | Conditional projection error ≤0.0001 per coordinate |
| Approximate | SGBM 3WAY + fused 8-bit aggregation + FP32 projection | **1.66×** | **1.47×** | **1.43×** | 254.125 px disparity; 177.384 XYZ; up to 8.93% invalid-mask changes on stress input | Cost error ≤2445; no global disparity/XYZ bound |
| Approximate | StereoBM + SAD patch + FP32 projection | **2.10×** | **1.81×** | **1.53×** | 0 px disparity; 0.00001526 XYZ | Conditional projection error ≤0.0001 per coordinate |

XYZ errors are absolute per-coordinate values in the experiment’s Q-matrix units. Maxima cover the tested disparity ranges; the 8-bit maxima are measured on jointly valid pixels (finite XYZ) of a separate 1280 × 800 stress-image pair. The exact variant produces bit-identical disparity and XYZ outputs in the tested cases. In the earlier [primary timing matrix](integrated/README.md#primary-matrix-results), the exact StereoBM SAD patch alone improved total time by 1.03×, 1.06× and 1.10× at D=64/128/256. FP32 projection preserves disparity and has a conditional absolute XYZ error bound of 0.0001 coordinate units. The 8-bit SGBM variant can change disparity and validity classifications substantially and remains experimental.

For 3D projection alone, the FP64 specialization is 3.25–3.41× faster than OpenCV in QEMU. The FP32 specialization is 5.55–6.03× faster than OpenCV in the same measurement matrix. On native AMD EPYC, specialized FP32 projection is approximately 1.6× faster, and the D=64 SGBM pipeline falls from 151.4 ms to 143.1 ms. Physical Raspberry Pi 5 timing and the 100 ms target remain unverified.

[Full timings, accuracy and measurement protocol](integrated/README.md#identity-verified-full-frame-rerun)

## Formal verification

| Optimization | Proved with NoCompiler/Lean | Remaining proof obligation |
| --- | --- | --- |
| Exact FP64 projection | Conditional bit equality of the actual AArch64 row paths, including scalar/SIMD arithmetic, memory writes and fallback; fetched row execution from geometry entry | Reference conversion/minimum-scan linkage, outer image loop and initial caller contracts |
| FP64 → FP32 projection | Conditional absolute error ≤0.0001 per XYZ coordinate for the measured decoded row, including vector and scalar tails | Establish caller invariants and fetched-execution/ABI-return linkage |
| Exact StereoBM SAD | Conditional decoded-loop equivalence for both optimized ELF clones, including writeback and control | Caller invariants, exit scratch-register liveness and Step/Reach linkage |
| Exact SGBM instruction patches | Selected scheduling slices proved; larger rewrites tested byte-for-byte | Full BT and aggregation loop equivalence |
| Approximate 8-bit SGBM | Integer recurrence and cost-error bounds, conditional winner stability | Whole-matcher machine proof and useful disparity-error guarantee |

The exact FP64 conditional result was tested against OpenCV on 14,850,558 XYZ components, with zero mismatches. All major proof claims have reproducible Lean scripts and measured ELF byte audits. The end-to-end ROS pipeline has yet to be formally verified.

[Exact FP64 and mixed-precision proof details](approx/README.md) · [StereoBM proof review](approx/CORE_PROOF_REVIEW.md)

## What was optimized

| Stage | Exact optimization | Approximate optimization |
| --- | --- | --- |
| Matching cost | BT NEON instruction rewrite (3.3% fewer guest instruction slots) | — |
| SGBM path aggregation | Reused SIMD loads and simplified selection (2.5–5.5% fewer guest slots) | Fused 8-bit cost generation and three-direction byte state |
| StereoBM matching | Widening SAD update; preserves tested disparity bytes | — |
| Subpixel interpolation | — | Bounded correction (≤0.25 px); negligible native speedup |
| 3D projection | Specialize the calibrated Q matrix and share a reciprocal, retaining FP64 | Use FP32 intermediates with a proved conditional error bound |

FP64 projection specialization is the strongest measured exact pipeline improvement. The SGBM quantization experiment has an integrated three-path cost bound of 2445, but the real-image stress test changes 8.22–8.93% of validity classifications. Small instruction savings also do not imply equivalent elapsed-time gains.

## Details and reproduction

- [Exact optimization experiments and native baselines](EXPERIMENTS.md)
- [Integrated benchmark and reviewed full-frame measurements](integrated/README.md#identity-verified-full-frame-rerun) · [Raw results](integrated/results/)
- [Approximation bounds and exact canonical-Q proof](approx/README.md) · [Proof certificates](certs/) · [Approximate results](approx/results/)
