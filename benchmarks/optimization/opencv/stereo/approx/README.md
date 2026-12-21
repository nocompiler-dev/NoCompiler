# Error-bounded stereo optimization

Three opt-in OpenCV 4.12.0 optimizations explore lower arithmetic precision. The exact FP64 specialization also provides a reference for the FP32 variant.

## Results

| Optimization | Speedup | Precision impact |
| --- | --- | --- |
| Canonical-Q FP64 projection | 3.25–3.41× QEMU, ~1.6× EPYC (projection only) | Bit-identical tested XYZ |
| Canonical-Q FP32 projection | 5.6–6.1× QEMU, ~1.6× EPYC (projection only) | Max absolute XYZ error 0.00001526 units; max relative error ~1.2 × 10⁻⁷ |
| Subpixel bucket interpolation | No meaningful native improvement | Max 0.25 px disparity error |
| 8-bit single-path aggregation | 1.43–1.59× QEMU; native slowdown | Max 249 px disparity change; ~4% of winners certified |
| Fused three-path byte aggregation + FP32 | 1.43–1.66× full-frame QEMU | Real-image stress test: max 254.125 px disparity error and up to 8.93% validity changes |

QEMU measurements use AArch64 NEON binaries. Native measurements use AMD EPYC. For the 5 MP pipeline and full-frame benchmarks, see [integrated results](../integrated/README.md).

## Formal verification status

| Method | Guarantee | Scope |
| --- | --- | --- |
| FP64 specialization | Exact XYZ bits | Conditional fetched AArch64 row equivalence, including fallback; full image/caller composition remains open |
| FP64 → FP32 | Absolute error ≤0.0001 per XYZ coordinate | Conditional decoded machine-code row proof, including SIMD groups and scalar tails |
| Subpixel approximation | Error ≤0.25 px under admitted inputs | Lean arithmetic and filtering lemmas; full machine-code proof remains open |
| 8-bit path aggregation | Recurrence cost-error bound and conditional winner stability | No global disparity/depth error bound; full machine-code proof remains open |

The FP32 coordinate proof assumes the canonical Q geometry, FPCR=0, finite numerator magnitude ≤1296 and denominator **10 ≤ W ≤ 2560**. Excluded pixels use the exact fallback in the tested implementation. Caller invariants and whole-image execution are separate remaining obligations.

## Depth accuracy

For depth Z = B/d, if both disparities are at least m > 0 and their difference is at most δ, the relative depth error is at most δ/m. A 0.25-pixel disparity difference permits up to 2.5% relative depth error at m=10 px and 0.5% at m=50 px. This guarantee does not apply to uncertain quantized disparity winners.

## Details and reproduction

- [Approximate experiments, conditions, measurements and commands](EXPERIMENTS.md)
- [Exact FP64 reprojection proof, actual ELF binding and remaining obligations](EXACT_REPROJECTION.md)
- [Core verifier and mixed-precision proof review](CORE_PROOF_REVIEW.md)
- [Raw benchmark results and proof receipts](results/)
