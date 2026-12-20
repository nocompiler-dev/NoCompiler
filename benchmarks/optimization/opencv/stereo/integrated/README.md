# Integrated OpenCV stereo pipeline (AArch64)

Third-round experiments on the same pinned OpenCV 4.12.0 revision
`49486f61fb25722cbcf586b7f4320921d46fb38e`. The original library remains read-only. All experimental matchers are compiled into separate shared libraries and enabled explicitly. The subsequent [review and identity-verified rerun](REVIEW.md) adds fail-closed loaded-ELF validation, per-frame correctness enforcement and new fused-cost experiments. The original timing tables below predate those runner checks.

## Measurement protocol

- 2592×1944 grayscale, synthetic textured pair with row-varying displacement `1 + (D-2)*y/height`, RNG seed 123. D=64/128/256, four OpenCV threads. SGBM_3WAY with minD=0, block=5, P1=200, P2=800, cap=31, uniqueness=10, disp12MaxDiff=1 and speckle disabled. StereoBM uses block=9 and its usual defaults.
- AArch64 OpenCV and the harness are Cortex-A76-targeted Zig/Clang `-O3` NEON binaries, executed by QEMU user mode on the EPYC 9R14 host. This is an emulation measurement, with host scheduling/translation variability. The native timings in the parent report are a separate experiment. No Pi 5 timing was collected.
- Each matrix has two rounds, one warmup and one timed frame per process. Within each D the first round uses a seeded randomized order and the second reverses it, including reverse D order. The complete matcher (including consistency checks, median filtering and stripe assembly) and **one** selected projection are timed separately, and the total is the actual elapsed sum. Input generation, hash/dump work and accuracy audits are excluded. The calibrated-camera preprocessing and output serialization stages are outside this harness.
- Baseline uses the unmodified OpenCV library and its float conversion plus `reprojectImageTo3D`. FP32 variants use the canonical-Q specialization from round two, including its minimum scan and exact double fallback. The output is CV_32FC3 for all variants. No alternative projection is run inside a timed trial.
- The three performance matrices total 156 timed full-frame trials: 96 primary, 36 follow-up and 24 schedule-only composition trials. A separate three-frame full-size reference audit and 21 single-frame representative-data trials are quality checks. Reported speed ratios use the baseline from the same matrix and matcher. Raw rows include hashes of every frame, selected-path fallback counts and round/order. `summary.csv` gives the per-round speed-ratio range as well as ratio of medians.

## Binary composition

`relocate_patches.py` uses the pinned SHA, original containing symbol, fixed relative instruction offset, exact original bytes and 16 surrounding bytes on each side. It reassembles same-size replacements and refuses mismatches. The selected aggressive set combines the BT bounds, BT widening/shift pair and left/top and right aggregation windows. The schedule-only set instead uses bounds, BT control and two scheduling windows (the latter overlap the aggressive set). The exact patches are applied both to unmodified and rebuilt libraries. In the 8-bit path the original left/top and right windows are bypassed by design; BT still executes the patched cost routine. The `combined` ELF contains all five selected windows plus both opt-in features.

The subpixel bucket is the previous experiment's ±4/0 fixed-point correction, with exact division if the center is not a minimum. Defaults remain original division. `NC_STEREO_SUBPIXEL_BUCKET=1` is restricted to minD=0, D=64/128/256 and speckle disabled in 3WAY. The earlier Lean `subpixel_range`, `subpixel_bucket`, `subpixel_floor_ceil` and `median9_within` lemmas establish the quarter-pixel correction bound, sign/zero and integer floor/ceil preservation, and median nonexpansiveness under the stated center-minimum and invalid-value assumptions. With unchanged integer winner and right-map collision decisions, those conditions preserve the consistency classification. The byte aggregation can change the winner, uniqueness test and collision decisions, so the bucket bound only compares interpolation on the same cost volume.

The real byte aggregation is opt-in `NC_STEREO_AGG8=1` on AArch64 grayscale 3WAY with D=64/128/256, minD=0, P1=200, P2=800, 5×5 block, effective prefilter cap 31, enough image extent and speckle disabled. Existing BT, block sums, stripe overlaps, uniqueness, pseudo-LRC, and median remain in the pipeline. Unsupported configurations dispatch to the original matcher. The compact implementation uses separate byte arrays for left/top/right state and a byte unary row. The forward loop computes and stores the quantized unary vector once while updating left and top; the reverse loop uses those same bytes, widens the three path sum, and applies the original lane-local tie rule and selection routine. The follow-up padded implementation uses 16-byte sentinel tails to remove last-block lookahead branches, pixel indices to avoid division, and unscaled widened sums to remove two SIMD shifts per block. The latter has an additional uniqueness-ratio guard `<=64` so the scaled threshold would fit signed 16 bits. The original 16-bit BufferSGBM3Way allocations are retained in this experiment, so the byte working state reduces traffic in aggregation but does not establish a total memory-footprint saving.

## Primary matrix results

Median total pipeline ms (ratio of baseline median to candidate median). BM is compared against its own unmodified matcher. A ratio above one indicates a speedup. These are QEMU elapsed times, with the same D, input and matcher settings on each paired comparison.

| Variant | D64 | D128 | D256 |
|---|---:|---:|---:|
| Unmodified 3WAY | 3337.0 (1.00×) | 4948.7 (1.00×) | 7913.9 (1.00×) |
| BT patches | 3381.5 (0.99×) | 5028.3 (0.98×) | 8852.2 (0.89×) |
| Left/top patch | 3347.4 (1.00×) | 4949.0 (1.00×) | 7932.9 (1.00×) |
| Right patch | 3331.1 (1.00×) | 4925.5 (1.00×) | 7882.0 (1.00×) |
| Schedule-only set | 3255.1 (1.03×) | 4760.4 (1.04×) | 7537.3 (1.05×) |
| All compatible aggressive patches | 3373.6 (0.99×) | 5033.4 (0.98×) | 8039.1 (0.98×) |
| Rebuilt, both options disabled | 3209.8 (1.04×) | 4703.4 (1.05×) | 7498.5 (1.06×) |
| Bucket only | 3207.1 (1.04×) | 4741.7 (1.04×) | 8193.6 (0.97×) |
| FP32 projection only | 2209.9 (1.51×) | 3823.1 (1.29×) | 7635.1 (1.04×) |
| Patches + bucket | 3249.4 (1.03×) | 4761.6 (1.04×) | 7597.1 (1.04×) |
| **Patches + bucket + FP32** | **2240.3 (1.49×)** | **4076.8 (1.21×)** | **6910.8 (1.15×)** |
| Compact byte aggregation only | 3286.7 (1.02×) | 4836.8 (1.02×) | 7797.5 (1.01×) |
| **Compact byte + patches + bucket + FP32** | **2197.5 (1.52×)** | **3794.5 (1.30×)** | **6894.9 (1.15×)** |
| Unmodified BM | 2254.5 (1.00×) | 2909.2 (1.00×) | 4117.1 (1.00×) |
| BM SAD patch | 2186.1 (1.03×) | 2738.6 (1.06×) | 3758.2 (1.10×) |
| **BM SAD patch + FP32** | **1031.3 (2.19×)** | **1607.3 (1.81×)** | **2649.2 (1.55×)** |

The cumulative 3WAY projection phase falls from ~1354–1358 ms to ~227–247 ms. The aggressive binary set itself slightly regresses end-to-end QEMU time. The 8-bit compact matcher is slower than the rebuilt exact-disabled control at all D; it saves little overall against the original. The rebuilt control and baseline differ in generated code/layout, and timing also varies with host load. In particular some D256 trials were much slower than their paired repeats. The cumulative speed-ratio ranges are 1.47–1.52, 1.17–1.26, and 1.14–1.16. All exact patch variants and the rebuilt default have identical full disparity and XYZ bytes on these cases.

### Padded byte path follow-up (36 timed trials)

| Variant | D64 | D128 | D256 |
|---|---:|---:|---:|
| Unmodified 3WAY | 3341.9 (1.00×) | 5137.9 (1.00×) | 7936.0 (1.00×) |
| FP32 projection only | 2281.8 (1.46×) | 3826.4 (1.34×) | 7313.7 (1.09×) |
| Bucket + FP32, no binary patches | 2079.7 (1.61×) | 3589.9 (1.43×) | 6385.7 (1.24×) |
| Compact byte + patches + bucket + FP32 | 2194.1 (1.52×) | 3821.8 (1.34×) | 6813.1 (1.16×) |
| **Padded byte + patches + bucket + FP32** | **2027.1 (1.65×)** | **3631.6 (1.41×)** | **6252.5 (1.27×)** |
| Padded byte + bucket + FP32, no binary patches | 1983.1 (1.69×) | 3508.2 (1.46×) | 6181.5 (1.28×) |

The padded cumulative matcher medians are 1802.6 / 3399.7 / 6008.4 ms versus compact byte matcher 1969.3 / 3590.1 / 6568.0 ms, a 5–9% reduction. The corresponding end-to-end gain versus the unmodified OpenCV baseline is 1.65× / 1.41× / 1.27×, with paired ratio ranges 1.59–1.71, 1.36–1.47, 1.20–1.34. Dropping the aggressive binary patch set gives the fastest measured byte-state pipeline in this matrix. Compact and padded candidate hashes match on each D, including when the aggressive patches are absent. The byte-state layout thus improves performance without introducing additional observed approximation error beyond the chosen quantization and optional bucket.

### Proof-friendly schedule-only composition (24 timed trials)

The schedule-only patch set was also combined with the same output projection and optional bucket, to isolate the variant for which all four instruction windows have exact slice proofs. Fresh interleaved measurements follow.

| Variant | D64 | D128 | D256 |
|---|---:|---:|---:|
| Unmodified 3WAY | 3247.0 (1.00×) | 5114.4 (1.00×) | 7586.1 (1.00×) |
| FP32 projection only | 2336.5 (1.39×) | 3643.7 (1.40×) | 6423.1 (1.18×) |
| **Schedules + FP32 (exact disparity)** | **2149.3 (1.51×)** | **3667.8 (1.39×)** | **6490.3 (1.17×)** |
| Schedules + bucket + FP32 | 2118.8 (1.53×) | 3602.5 (1.42×) | 6473.0 (1.17×) |

The paired speed ranges for schedules + FP32 are 1.50–1.52, 1.30–1.49, and 1.17–1.17. The independent effect of scheduling is small and mixed relative to FP32 alone. All schedule+FP32 disparity bytes equal the baseline; its coordinate maximum error is 1.526e-5. Adding bucket yields the same disparity and XYZ hashes as the primary bucket+patch+FP32 stack (quarter-pixel maximum error and unchanged invalid classifications).

## Accuracy and proof scope

The accuracy comparator computes disparity errors in pixels over jointly valid samples, invalid mask changes over all pixels, and coordinate-wise XYZ and Z MAE/p99/max over jointly valid finite coordinates. It separately records all jointly finite XYZ and nonfinite classification changes, plus ideal synthetic shift accuracy in a common interior excluding a 4-pixel boundary and the left D-pixel disparity-search border. A depth contract requiring both disparities >=1, 10, or 50 pixels has separate statistics. Full output hashes must repeat; exact/default variants must match the baseline byte-for-byte, projection-only variants must preserve disparity bytes and satisfy the observed coordinate tolerance, and bucket-only variants must preserve the invalid mask and satisfy the observed quarter-pixel tolerance. `accuracy.csv` contains all metrics, including BM compared both with BM baseline and with 3WAY baseline.

### Mathematical contracts

The pinned 3WAY cost volume `C` contains a P2 bias. For this grayscale cap-31 configuration the clipped derivative difference is at most 62, intensity BT difference is at most 255 before the right shift by two, and each pixel cost is at most 125. The 5×5 sums have unary `U=C-800` in [0,3125], with replicated border samples under the same bound. Exact normalized path state is `U + min(a,b+P1,n+P1,m+P2)-m`, with state in `[U,U+800]` by normalization. The byte recurrence uses `q=floor(U/16)`, P1'=13, P2'=50. Thus `q<=195`, state <=245, and the widened three-path sum <=735 (<=11760 when scaled by sixteen). Saturating neighbor/cap addition preserves the minimum because an unshifted previous lane is <=245. No signed or byte modular overflow occurs under these hypotheses.

The scaled 8-bit state for each path differs by at most 815 cost units, independent of path length. P1 is rounded from 200 to 208 at the original scale; the coarse bound uses the unchanged normalized P2 range and the unary residual. Three-path sum error is <=2445. A strict approximate margin >4890 certifies the exact unique integer winner. A strict raw unary gap >800 is another sufficient certificate. Neither margin alone establishes unchanged uniqueness rejection, subpixel value or consistency mask.

The optional reference-audit build evaluates the original exact recurrence per stripe alongside the byte state (outside performance runs). It additionally propagates error-spread certificates. If the previous lane errors lie in an interval of width `s`, the rounded P1 candidate can increase the interval width by at most 8; normalization cancels when comparing two lanes. After correcting the unary residual, the pairwise error spread is bounded by `s+8`. Update each directional spread by `min(1630,s+8+maxResidual-minResidual)`, initialized to zero for the appropriate row/stripe border. A strict corrected three-direction margin greater than the sum of prior spreads plus 24 certifies the integer winner. The audit checks actual reference winners and cost bounds, counts wrong certificates and range violations, and reports uncertainties. These conditional integer bounds do not imply small disparity error for uncertified candidates. There is no per-pixel exact fallback in the speed variants, because previous-path state and pseudo-LRC collisions couple pixels. The guarded exact-default path is available for all input configurations. The small AArch64 differential guard matrix matched original/default-disabled hashes for both layouts and checked unsupported P1/P2, block size, cap, speckle, alternate modes, color, min disparity, other D, and the padded high-uniqueness guard. White/black, checkerboard and random supported inputs gave identical compact/padded hashes and zero raw-range violations across 28 audited stripes.

Lean files [`AggregationBounds.lean`](AggregationBounds.lean) and [`MachineLanes.lean`](MachineLanes.lean) prove BT/unary range arithmetic, saturated byte lane equivalence to widened recurrence, scaled three-path error/margins, corrected spread bounds, and equivalence of removing the common scale from uniqueness/subpixel arithmetic including zero curvature. `MachineLanes` decodes actual UMIN/UQADD/SQSHRUN/ADD/SUB words from the measured compact ELF. Its recurrence theorem uses the existing NoCompiler `vlaneR` lane semantics, with actual saturation/min semantics and the narrowing operation proved against the mathematical byte update. The proof script byte-checks those instruction words in the actual library. These are local lane and arithmetic proofs, with memory layout, shuffles, loop induction and full OpenCV control flow outside their formal scope. The BV theorems depend on the reported `bv_decide` native decision axioms; arithmetic `omega` theorems show only the standard Lean axioms. No integer-vector approximate whole-matcher theorem is claimed.

The FP32 row projection specialization uses Q with numerators `(x-cx,y-cy,1000)` and denominator `W=10*d`, exact in binary32 for the fixed-point input. It dispatches inadmissible denominators and OpenCV's missing-minimum convention to exact double arithmetic. The earlier operation-level bound 0.0001 on each admitted coordinate covers `|n|<=1296, 10<=W<=2560`. The actual linked row kernel shares reciprocals across XYZ. The ELF-bound scalar/four-lane FP32 proofs compare direct division to reciprocal multiplication, and the subsequent [conditional decoded mixed-precision row proof](../approx/CORE_PROOF_REVIEW.md#decoded-row-proof-and-caller-obligations) covers the measured FP64/FP32 row code through vector and scalar memory stores to RET under its explicit caller contracts. The exact 3WAY aggressive BT/aggregation patches have differential evidence and prior lane identities; the full-loop machine-level equivalence remains open. The four schedule-only windows pass kernel-only slice checks with standard Lean axioms and actual full-observation ELF-bound region proofs. Rebinding all four scheduling windows in the rebuilt schedule+bucket library, and the bounds window at the relocated compact and padded aggressive-library addresses, also passed. Ten actual ELF-bound full-observation region proofs passed in total, plus the four kernel-only slice checks. Both FP32 ELF-bound certificates replayed on the exact `project.so` linked by the timed harness (SHA-256 `2c8351cc7111ed8ce0b9c83f48c9e85e09e4ff888035ab0a0b6a7659a6144f79`). The mixed-precision scalar ELF attempt was rejected at inference (unknown status); the decoded row proof and operation-level precision theorem supply separate conditional bounds. See [proof receipts](results/proofs/).

### Synthetic output comparison (5 MP)

Each entry is relative to the unmodified 3WAY result with the same D. Disparity and XYZ are jointly-valid statistics (XYZ additionally requires both coordinates finite). Compact and padded byte cumulative outputs are identical throughout the follow-up, so the byte-stack error table applies to both.

| Variant | D | Invalid changes | Disparity MAE / p99 / max (px) | XYZ MAE / p99 / max (Q units) |
|---|---:|---:|---:|---:|
| Patches + bucket + FP32 |64|0|0.01338 / 0.1875 / 0.25|0.01990 / 0.19040 / 57.56|
| Patches + bucket + FP32 |128|0|0.02713 / 0.1875 / 0.25|0.01992 / 0.19390 / 57.56|
| Patches + bucket + FP32 |256|0|0.05456 / 0.1875 / 0.25|0.01995 / 0.19352 / 34.53|
| Byte + patches + bucket + FP32 |64|35|0.01379 / 0.1875 / 53|0.02024 / 0.19750 / 43.17|
| Byte + patches + bucket + FP32 |128|19|0.02773 / 0.1875 / 104.25|0.02038 / 0.20395 / 43.17|
| Byte + patches + bucket + FP32 |256|31|0.05595 / 0.1875 / 227|0.02032 / 0.20242 / 34.53|

Projection alone preserves exact disparity and the maximum XYZ error is 1.526e-5 (all three D). The compact byte-only disparity MAE is 0.000686 / 0.001201 / 0.002584 px, with p99 0 / 0.0625 / 0.0625 and maxima 53 / 104.4375 / 227 px. The full byte stack has 16 / 8 / 18 jointly-valid errors >1 px and the listed invalid-mask changes. All variants with only exact binary scheduling, BT or aggregation patches match the reference bytes. For the synthetic common interior, baseline and the byte-stack candidates have full validity and zero errors >1 px against the constructed row displacement; the rare large discrepancies relative to the baseline occur outside that interior.

The independently run exact-path audit produced byte-for-byte identical final disparity/XYZ dumps to the timed compact byte stack. Counts below are pre-uniqueness integer candidates, including stripe overlap, so they exceed the corresponding visible search area. The strict coarse 4890-cost margin certified zero candidates; the propagated spread test accounted for all certifications in this run. The audit found zero raw-range violations, cost-bound violations or wrong certified winners.

| D | Audited candidates | Certified (fraction) | Actual integer winner changes | Max observed sum-cost error |
|---:|---:|---:|---:|---:|
|64|5,308,800|2,508 (0.0472%)|1,534|151|
|128|5,174,400|2,236 (0.0432%)|2,682|155|
|256|4,905,600|1,167 (0.0238%)|5,211|252|

More than 99.95% remain uncertain under this conservative certificate. The performance variant returns the approximate output for admitted settings, with zero exact aggregation fallback pixels. The unsupported-configuration guard uses exact aggregation for the entire matcher. Projection fallback counts for the byte stack are 124,862 / 249,364 / 498,479 pixels (~2.48%, 4.95%, 9.89%), including missing/minimum or out-of-range denominators. The reference audit executes the exact path too and is untimed for speed claims.

### Representative-image stress test

On the same 1280×800 unrectified OpenCV-extra pair, byte-state errors are much larger than on the synthetic scene. This input has no calibrated geometric ground truth, so compare with unmodified SGBM outputs and use it to expose instability rather than report absolute reconstruction accuracy.

| D | Byte invalid changes | Byte disparity MAE / p99 / max (px) | Byte XYZ MAE / p99 / max (Q units) |
|---:|---:|---:|---:|
|64|91,442 (8.93%)|0.4658 / 9.9375 / 63|1.0074 / 20.889 / 175.81|
|128|89,094 (8.70%)|0.5774 / 11.25 / 127|0.9243 / 20 / 176.57|
|256|84,169 (8.22%)|0.9337 / 14.6875 / 254.125|0.9055 / 20 / 177.38|

Again compact and padded byte-stack hashes match. Across D the bucket+patch+FP32 stack preserves the invalid mask with disparity MAE 0.07210 / 0.07634 / 0.08132 and p99/max 0.25 px. FP32 alone preserves disparity exactly with max coordinate error 7.63e-6. All-finite XYZ errors for the byte stack including invalid-mask disagreements can approach 10,000 due to OpenCV's missing-Z sentinel; the table excludes invalid pairs. These measured changes prevent a general small-disparity-error or depth-accuracy claim for the 8-bit path.

### Depth and StereoBM

For canonical Q, `Z=100/d`. The earlier Lean depth theorem gives `|Z-Z'| <= |B|*delta/m^2` when both disparities are at least `m>0`, and `B=focal_length*baseline` in the calibrated model. For a 0.25 px perturbation, `m=10` gives 0.25 illustrative depth units (2.5% relative); `m=50` gives 0.01 units (0.5% relative). The bucket stack's measured max Z error on both disparities >=10 px is ~0.2323 units on all synthetic and representative cases. At the same cutoff the byte-stack real-pair max Z errors are 8.39 / 8.92 / 9.22 units. The cost bound gives no useful universal depth tolerance for uncertified winners. Customers need range and accuracy requirements, rectified/calibrated data and a policy for uncertain pixels or exact recomputation.

BM SAD patch preserves full outputs and the FP32 projection preserves its exact disparity. BM is a different matcher and should be assessed on its own quality. Versus unmodified 3WAY, baseline BM changed 55,392 / 108,766 / 268,058 invalid classifications on synthetic data, and 503,055 / 455,187 / 396,350 on the unrectified real pair. Synthetic common-interior BM has 388 / 1,619 / 5,456 errors >1 px against the constructed displacement and lower validity. The optimized BM pipeline is 2.19× / 1.81× / 1.55× faster than unmodified BM in QEMU. It is a separate alternative requiring customer-quality validation.

The existing native EPYC 3WAY D64 result with specialized projection is 143.1 ms, and the matcher alone is ~129 ms in that earlier experiment. The current integration demonstrates combined QEMU improvement and exposes a major real-data risk for the 8-bit matcher. A board-level 100 ms claim requires actual target hardware and complete customer pipeline measurements; no such timing is available.

## Reproduction

Use the same pinned source and builds from the [parent experiment](../EXPERIMENTS.md), then the [projection build](../approx/README.md). For the measured checkout the shared build root was `/tmp/nc-stereo-1000`, source `/home/ec2-user/work/opencv/src` and glibc sysroot `/home/ec2-user/work/opencv/sysroot`. The existing baseline ELF SHA is checked by the patch script. Set `NOCOMPILER` to the local CLI built from the repository and ensure the Lean environment is built. No original ELF is overwritten.

```sh
export STEREO_WORK=/path/to/stereo/work
export OPENCV_SOURCE=/path/to/pinned/opencv
export SYSROOT=/path/to/aarch64/sysroot
export NOCOMPILER=/path/to/nocompiler
# From this directory, after parent and approx AArch64 builds:
./build_all.sh
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$STEREO_WORK/integrated/full"
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$STEREO_WORK/integrated/followup" \
  --variants baseline fp32 bucket_fp32 agg8_cumulative agg8_padded_cumulative agg8_padded_f32
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$STEREO_WORK/integrated/schedule-composition" \
  --variants baseline fp32 schedules_fp32 schedules_bucket_fp32
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$STEREO_WORK/integrated/audit" \
  --variants agg8_reference_audit --rounds 1 --warmups 0 --audit
python3 audit_results.py "$STEREO_WORK/integrated/audit" "$STEREO_WORK/integrated/full"
./verify_guards.sh
./verify.sh
./verify_schedules.sh
for matrix in full followup schedule-composition; do
  python3 accuracy.py "$STEREO_WORK/integrated/$matrix"
  python3 summarize.py "$STEREO_WORK/integrated/$matrix/timing.csv" > "$STEREO_WORK/integrated/$matrix/summary.csv"
done
```

Representative data is the 1280×800 unrectified OpenCV-extra fisheye stereo pair (extra commit `b6db059e9b80072d80d009d2ab344f8606a8e964`) `testdata/cv/cameracalibration/fisheye/calib-3_stereo_from_JY/{left,right}/stereo_pair_000.jpg`, converted to grayscale raw as in round two. This is a quality stress test without calibrated depth ground truth. Use:

```sh
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$STEREO_WORK/integrated/real" \
  --variants baseline fp32 cumulative agg8_cumulative agg8_padded_cumulative bm_baseline bm_cumulative \
  --width 1280 --height 800 --scene raw --raw left.raw right.raw --rounds 1 --warmups 0
python3 accuracy.py "$STEREO_WORK/integrated/real"
```

The `results/` directory contains raw timing/accuracy summaries, guard and reference audit results, exact library hashes and patch manifests, and proof receipts. Binary dumps and rebuilt libraries remain under the local work root. Rebuilding at another path can change ELF/debug metadata; the manifest records the exact measured binary, and the patch script validates its instruction context before composing variants.
