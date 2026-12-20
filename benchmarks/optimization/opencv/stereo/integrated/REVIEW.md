# Reviewed stereo integration and reproducibility

The review strengthens the measured pipeline's evidence while preserving the original OpenCV library and opt-in behavior. The earlier integrated measurements remain useful historical trials, and the new matrices record loaded-object evidence for each trial.

## Fail-closed execution and replay

- `loaded_calib3d.py` requires the requested ELF before launching, and rejects a patched variant whose resolved path or SHA-256 equals the baseline. The C++ harness obtains the actual dynamic definitions of StereoSGBM, StereoBM and reprojection via `dlsym`/`dladdr` (avoiding native PLT addresses), verifies the executable mapping's device/inode from `/proc/self/maps`, and reports the resolved path and inode. The runner verifies the same inode and SHA-256 before/after execution and fails on a missing/mismatched marker, path, inode or hash. The integrated CSV records these actual loaded identities, with stderr retaining the per-frame checks. The original, differential, approximate and integrated runners all use this check. A standalone path-only benchmark does not load OpenCV.
- Every warmup and measured projection frame checks exact specialization equality (including signed zero, NaN classification and infinity sign), missing-value sentinel classification, nonfinite agreement, exact fallback behavior, admitted finite coordinate error <=0.0001, and the optional checked four-lane block. The original approximate harness also checks deterministic reference bytes on every iteration. All checks run after timing endpoints. The integrated runner writes each timed frame, byte-compares repeat outputs with the first frame, then discards only the repeat dump. A separate native accuracy process checks every distinct first-frame output against its unmodified matcher reference and enforces the exact, projection and bucket contracts. Quantized matcher errors are measured explicitly, as their global disparity tolerance is unproved.
- `replay_proof.py` truncates old output receipts, runs the requested proof command, verifies exit success, proved status, accepted verdict, scope, theorem identity and both ELF hashes. Region receipts use their explicit entry address and function receipts use their symbol. Expected proofs fail replay on any failure or non-proved receipt. Optional proof attempts record their status/exit explicitly. The mixed-precision operation-level theorem and actual direct machine-code proof remain distinct.
- `review_regressions.sh` exercises missing variant paths on all four runner families, baseline aliases, loading the wrong actual ELF, absent identity, file-hash mutation, non-proved receipt with successful CLI exit, and failed CLI replay. Native and QEMU projection negative controls inject finite, exact, invalid, nonfinite, fallback, block and count errors. These exercise the same validators used in the full-frame harness. Differential and guard checks were rerun with actual loaded path/hash validation: 42 patched cases, 18 BM cases, the intentional right-index mutant was detected, default/unsupported guard hashes matched and 28 stripe range audits passed. The approximate 5 MP D64 shift/slant projection and subpixel runs passed every warmup/timed-frame check.

## Core proof results

The [core proof review](../approx/CORE_PROOF_REVIEW.md) now combines the independent conditional decoded-ELF loop theorems for both short-SAD clones (heads `0x165cc8` and `0x166fe8`) with the relational `Run` arithmetic slice theorems. Each decoded loop iteration includes the prefix loads, UABD, ring and SAD stores, pointer increments, comparison, branch and replacement fallthrough padding. Under explicit per-head content, permission and ring/SAD separation assumptions, the paired loops agree for any finite iteration fuel, with the entire state except v17/v19/v20 and PC compared by normalization, and PC compared separately exactly. The byte audit checks both complete 18-word ELF arrays and all bytes outside the windows. Open obligations are concrete OpenCV caller initialization and invariant preservation at every head, code/future-input separation, exit liveness of the three scratch registers, and the `Step`/`Reach` trace linkage. The automatic full-suffix checker rejection remains historical evidence; the stronger direct evaluator theorem uses a different proof route.

The existing AArch64 symbolic framework now has a sound UABD lift, with existing USUBL/USUBL2 reused. The focused UABD symbolic test and 192 QEMU integer SIMD register/FPSR oracle states passed. FDIV positive, zero-tolerance and tight positive-tolerance negative Lean regressions passed, as did 2,120 vector FP oracle states, 222 width conversions, and both decoder oracles. Application-specific constants and lemmas moved to `SubpixelBounds.lean` and `ProjectionBounds.lean`; generic reusable min-plus interval math stays in `IntegerBounds.lean`. Those integer lemmas are mathematical proof utilities, not an automatic integer approximation checker. The mixed-precision product budget uses a local helper; the core same-precision division/reciprocal rule already exists as `Diff.recipCongr`.

The actual `project4_exact` to `project4_approx` four-output mixed-precision machine attempt rejected, as did the mixed scalar attempt. The existing positive FP32 direct-division vs FP32 reciprocal-multiplication receipts cover their original narrow contract. The actual `project_row64` versus `project_row32` ELF-symbol attempt with bounded trip count 2592 and multiple four was rejected by loop inference (zero cuts). The fast row binary uses three interleaved output coordinates per input, outside the current single-output map contract. The later decoded-execution proof covers the measured FP64/FP32 row symbols under explicit per-head contracts. It proves every admitted XYZ word within 0.0001 through the four-pixel vector groups and scalar tails, with conditional progress to RET and phase memory framing. The [core proof review](../approx/CORE_PROOF_REVIEW.md#decoded-row-proof-and-caller-obligations) specifies the remaining ABI, caller invariant, permission, aliasing, setup/transition, and fetched-execution obligations. The benchmark-local analytic theorem and per-frame exact/FP32 numerical checks remain separate evidence.

The first strict replay of all integrated exact/FP32 receipts and the approximate proof script passed. The parent general-region ELF replay hit the 180-second timeout and the strict wrapper correctly returned failure; a fresh retry using the stable rebuilt Lean environment and an explicit 600-second limit passed all six parent ELF-region replays. After the core changes stabilized, the final four replay scripts also passed, with ten integrated region receipts, two FP32 function receipts, the BM arithmetic/ELF byte audit and the local selection/narrowing lemmas. The initial failed receipt and final accepted receipts are both retained in [review proofs](results/review/proofs/).

### Proof branch reconciliation

The independent review commits 6b9b025be, 3902236fa and 76f8c4978 are integrated with the strict runner review. The two application-local projection/subpixel modules use the independent names and namespace, with the median-of-nine lemma retained locally and the integrated selection imports updated. The independent both-clone decoded-loop proof is the principal SAD result. The earlier Run arithmetic proof is retained as a separate check of the typed symbolic route, along with the sound UABD lift, kernel checks and QEMU oracles. The shared verify_bm.sh requires complete code-array/ELF matching by default and is called from both the parent and integrated strict suites. Optional approximate or automatic loop attempts retain explicit rejection receipts.

The [merged proof evidence](results/review/merged-proofs/) contains fresh decoded-loop axiom and byte audits, the missing and baseline-as-patch negative controls, Lean build and oracle summaries, the actual mixed four-lane and row attempts, and strict ELF replay receipts. The BM differential rerun matched all 18 configurations byte-for-byte. Existing performance results were preserved, and all 106 recorded trials were checked against the nine actual calib3d image hashes plus the projection ELF hash. The merge changed proof and documentation code only, so no new full-frame timing matrix was necessary. The hardware limitation and all reported accuracy distributions remain the same.

### Decoded mixed-precision row integration

Commits through 75aaefa27 add the measured decoded row theorem and its negative controls. The approximate, integrated and core review proof entry points now invoke prove_row.sh as a required proof step against the exact AArch64 project.so. The standalone script checks every symbol byte and address, rejects independent one-byte mutations in both symbols, captures the ELF SHA-256 before and after replay, checks all 15 Lean modules and replays the numerical tight-tolerance counterexample. Automatic CLI mixed-precision attempts remain explicitly optional diagnostics. The authoritative [row proof replay evidence](results/review/row-proof/) records outcomes and the exact proved scope. The previous measured full-frame results remain applicable; no matcher or projection implementation changed.

## Meaningful aggregation alternatives

The fused unary experiment clones the pinned rolling BT block-cost update into the experimental 3WAY path. It emits the byte unary value directly from the final signed-16-bit cost vector using saturating right-shift narrowing before the vector is evicted. The next row still needs the exact rolling 16-bit cost, so it is retained. The forward byte aggregation now consumes the byte row directly, eliminating the redundant raw 16-bit cost read and conversion. It uses the padded path layout with unscaled sums and keeps the existing cost range and rounding contract. The branch-free emission variant overwrites intermediate byte values on the first stripe row; all later rows have one contribution, and the forward pass starts after all contributions. The expected logical traffic reduction is one byte per disparity candidate relative to the padded path: the 16-bit raw reread is replaced by an 8-bit unary read, while the byte write moves into the rolling update. The synthetic full frames have approximately 340 MB / 662 MB / 1.26 GB fewer logical reread bytes at D64/128/256, including overlap. These are algorithmic counts rather than measured hardware memory bandwidth. The actual `SQSHRUN` and store sequences, and removal of the conditional branch, are recorded in `results/review/fused-assembly.txt`. Both preserve the chosen quantization by construction, with byte comparisons against the padded layout in the benchmark. This is a memory-traffic experiment, with actual timing results below.

The existing 8-bit quantization can change integer winners, uniqueness rejection, collision ranking and pseudo-LRC masks. The new conditional selection lemmas use the actual ratio-10 SIMD uniqueness predicate `90*S_i <= 100*S_best`; a strict signed margin beyond `190E` preserves the classification when each sum error is at most `E` and the winner is unchanged. Strict collision rank margins beyond `2E` preserve right-map ordering for unchanged candidate indices and uniqueness decisions. [`SelectionMargins.lean`](SelectionMargins.lean) proves the clamped interpolation curvature/numerator/divisor error bounds `4E`, `36E`, `8E`; strict `44E` margins on the sign/zero thresholds preserve the two integer floor/ceil candidates. With the same right map these preserve the actual pseudo-LRC rejection predicate. These are conditional guarantees for the mathematical control decisions; they do not assert that the quantized measurements satisfy the margins. The exact normalized path range/saturation theorem and input-dependent winner certificate remain conditional on the stated cost range. In particular a three-direction cost error bound cannot provide a universal small disparity or depth error. The newly considered lossless representation stores each path's exact `L-min(L)` in bytes only when its span is <=255, preserving the directional minimum separately to reconstruct the original absolute summed cost. Under this guard, the transition is exactly a byte minimum with saturating +200: the same-disparity lane <=255 makes P2=800 and saturated missing-neighbor candidates unable to lower it. [`LosslessNarrow.lean`](LosslessNarrow.lean) proves this arithmetic, the eligibility bound and sum reconstruction. A wide path is required otherwise. The separate reference audit counts actual eligibility in all three directions before considering a more expensive adaptive 16-bit fallback implementation.

## Identity-verified full-frame rerun

60 actual 5 MP QEMU trials, two interleaved repeats at D64/128/256, four OpenCV threads, slant input and seed 123 as in the preceding experiment. All 60 loaded identities were validated and the 96 warmup/measurement projection correctness frame reports passed. Every repeated output is byte-compared before retaining the first-frame distribution. Times below are median matcher + projection milliseconds (speed ratio against the unmodified matcher in this matrix).

| Variant | D64 | D128 | D256 |
|---|---:|---:|---:|
| Unmodified SGBM 3WAY | 3371.8 (1.00×) | 5160.2 (1.00×) | 8998.4 (1.00×) |
| Canonical FP64 specialization | 2447.3 (1.38×) | 3776.0 (1.37×) | 7029.6 (1.28×) |
| Canonical FP32 specialization | 2213.3 (1.52×) | 3989.8 (1.29×) | 6820.5 (1.32×) |
| Schedule-only + FP32 | 2128.1 (1.58×) | 3648.3 (1.41×) | 6462.5 (1.39×) |
| Aggressive patches + bucket + FP32 | 2233.7 (1.51×) | 3889.8 (1.33×) | 7055.8 (1.28×) |
| Padded byte + patches + bucket + FP32 | 2114.7 (1.59×) | 3542.5 (1.46×) | 6340.1 (1.42×) |
| Padded byte + FP32, exact subpixel | 2102.4 (1.60×) | 3773.0 (1.37×) | 6230.2 (1.44×) |
| Fused unary byte + FP32, exact subpixel | 2036.1 (1.66×) | 3513.5 (1.47×) | 6295.0 (1.43×) |
| Unmodified StereoBM | 2276.4 (1.00×) | 2939.8 (1.00×) | 4085.3 (1.00×) |
| BM patch + FP32 | 1081.8 (2.10×) | 1628.5 (1.81×) | 2668.5 (1.53×) |

Paired ratios for the fused unary stack are 1.60–1.71, 1.46–1.48 and 1.34–1.52. Median matcher phase of the fused version is 1811.1 / 3281.6 / 6049.9 ms versus padded plain 1877.5 / 3539.0 / 5983.4 ms. The changes are mixed, with substantial matching-time variation in the D128 and D256 trials. QEMU wall times capture host scheduling and translation; no physical ARM speed inference is appropriate. The schedule-only + FP32 pipeline maintains exact disparity in this matrix. The subpixel bucket has negligible native benefit in the earlier experiments and is not needed for the new fusion tests.

### Specialization versus precision reduction

The projection-only phase separates the improvement from canonical-Q specialization (same FP64 intermediate and identical tested output) from further FP32 precision reduction. Measurements include conversion or exact fallback as appropriate. These differences are much more stable than total matcher timing.

| D | OpenCV conversion + XYZ ms | Specialized FP64 ms | Specialized FP32 ms | Specialization gain | FP32 over FP64 |
|---:|---:|---:|---:|---:|---:|
|64|1366.6|400.3|226.7|3.41×|1.77×|
|128|1362.2|404.7|233.5|3.37×|1.73×|
|256|1371.4|421.5|247.0|3.25×|1.71×|

The specialized FP64 projection produces identical disparity and XYZ output hashes on every trial. It passes per-frame exact numerical, signed-zero, nonfinite class and invalid sentinel checks. FP32 keeps identical disparity and has maximum finite coordinate error 1.526e-5 in the admitted contract. Schedules and BM SAD patches preserve tested disparity bytes; the source-generated byte state remains experimental. Fused and padded plain (both exact subpixel interpolation) match output bytes at all three D, with identical measured error distributions against the baseline. The previous bucket+byte cumulative result also repeats its earlier output hashes.

### Lossless narrow eligibility

The untimed exact-reference audit measured every directional state span, including stripe overlap, and confirmed the quantized audit output matched the timed padded plain result byte-for-byte. It also checked raw-cost bounds, cost-sum bounds and winner certificates.

| Input | D | Paths observed per direction | Eligible byte states (all directions) | Required wide fallback |
|---|---:|---:|---:|---:|
| 5 MP slant |64|5,308,800|0%|100%|
| 5 MP slant |128|5,174,400|0%|100%|
| 5 MP slant |256|4,905,600|0%|100%|
| 1280×800 real stress input |128|1,001,088|0.0701%|99.9299%|

This guard is mathematically lossless but has essentially no coverage at the selected P1/P2 and image settings. Encoding/decoding mixed byte/16-bit states would incur overhead for an almost universally wide path, so no adaptive lossless matcher is deployed. The audit records real-image pre-uniqueness winner changes of 162,647 at D128, zero certified winners and max observed sum-cost error 674 (within 2445). The synthetic audits certify the same 2,508 / 2,236 / 1,167 integer winners as the earlier experiment; zero wrong certificates, raw-range violations or cost-bound violations. These are independent of the subpixel bucket.

### Representative-image rerun without the subpixel bucket

Actual loaded ELF identities and frame correctness checks also passed for the unrectified OpenCV-extra stereo pair at 1280×800. The padded and fused unary variants use original exact subpixel division on the quantized cost volume and give byte-identical outputs. Errors below are relative to the unmodified 3WAY matcher. The pair is a stress input and has no calibrated ground-truth depth.

| D | Invalid changes | Joint valid disparity MAE / p99 / max (px) | Joint valid finite XYZ MAE / p99 / max (Q units) | Nonfinite class changes (coordinates) |
|---:|---:|---:|---:|---:|
|64|91,442|0.42769 / 9.9375 / 63|0.78823 / 17.1515 / 175.812|64,929|
|128|89,094|0.53607 / 11.25 / 127|0.73084 / 16.2896 / 176.569|54,117|
|256|84,169|0.88951 / 14.6875 / 254.125|0.72551 / 16.1616 / 177.384|41,874|

On the slant synthetic scene the same plain-byte variants have 35 / 19 / 31 invalid changes, disparity MAE 0.000686 / 0.001201 / 0.002584 px, p99 0 / 0.0625 / 0.0625 px and maxima 53 / 104.4375 / 227 px. The real stress input exposes much larger errors even with exact subpixel division. The quantized matcher is therefore unsuitable where the customer requires small pointwise disparity or depth perturbations. The normalization cost proof and conditional certificates still hold under their separate scopes. FP64 and FP32 specialization alone preserve all real-image validity and nonfinite classifications, with zero finite coordinate discrepancy for FP64 and maximum 7.63e-6 for FP32.

### Branch-free emission follow-up

A separate 18-trial identity-verified matrix isolates the unconditional final-cost emission variant with exact subpixel interpolation. It matches padded outputs byte-for-byte on all D and on a separate D128 representative-image check. Median total ms (ratio against that matrix's same unmodified baseline):

| Variant | D64 | D128 | D256 |
|---|---:|---:|---:|
| Unmodified 3WAY | 3355.5 (1.00×) | 4774.0 (1.00×) | 8379.4 (1.00×) |
| Padded byte + FP32 | 2045.5 (1.64×) | 3630.8 (1.31×) | 6173.1 (1.36×) |
| Branch-free fused unary byte + FP32 | 2143.4 (1.57×) | 3524.3 (1.35×) | 6361.4 (1.32×) |

The branch-free fusion is slower than padded at D64 and D256, and faster in the noisy D128 comparison. The direct fused variants demonstrably remove raw cost rereads and preserve the existing quantization output, but these QEMU results do not establish a consistent timing gain over the padded layout. Actual native ARM cache/memory-bandwidth profiling is needed before choosing a layout. The exact-state eligibility audit also shows why a guarded lossless byte representation is impractical for these settings. No accuracy improvement is claimed from either fusion.

## Reproduction

Run from this directory, after the pinned OpenCV builds and projection build. Use a local scratch output root with several GB free. The original library remains untouched.

```sh
export STEREO_WORK=/path/to/stereo/work
export OPENCV_SOURCE=/path/to/pinned/opencv
export SYSROOT=/path/to/aarch64/sysroot
export NOCOMPILER=/path/to/nocompiler
export OUT=/path/to/scratch/review
../approx/build.sh host
../approx/build.sh aarch64
./build_all.sh
./compile.sh host
../compile-bench.sh host
../compile-bench.sh aarch64
../review_regressions.sh
./verify_guards.sh
../differential.sh patched
../differential.sh bm
../differential.sh mutant
./verify.sh
./verify_schedules.sh
../approx/prove.sh
../prove.sh
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$OUT/full" \
  --variants baseline specialized64 fp32 schedules_fp32 cumulative agg8_padded_cumulative agg8_padded_plain_f32 agg8_fused_plain_f32 bm_baseline bm_cumulative
python3 summarize.py "$OUT/full/timing.csv" > "$OUT/full/summary.csv"
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$OUT/narrow-audit" \
  --variants agg8_narrow_coverage --rounds 1 --warmups 0 --audit
python3 narrow_coverage.py "$OUT/narrow-audit" "$OUT/full"
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$OUT/branchfree" \
  --variants baseline agg8_padded_plain_f32 agg8_fused_branchfree
python3 summarize.py "$OUT/branchfree/timing.csv" > "$OUT/branchfree/summary.csv"
# Use the same grayscale raw OpenCV-extra stereo pair as the earlier report.
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$OUT/real" \
  --variants baseline specialized64 fp32 agg8_padded_plain_f32 agg8_fused_plain_f32 bm_baseline bm_cumulative \
  --width 1280 --height 800 --scene raw --raw left.raw right.raw --rounds 1 --warmups 0
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$OUT/narrow-real" \
  --variants agg8_narrow_coverage --width 1280 --height 800 --scene raw --raw left.raw right.raw \
  --disparities 128 --rounds 1 --warmups 0 --audit
python3 narrow_coverage.py "$OUT/narrow-real" "$OUT/real"
python3 run.py --work "$STEREO_WORK" --sysroot "$SYSROOT" --output "$OUT/branchfree-real" \
  --variants baseline agg8_padded_plain_f32 agg8_fused_branchfree --width 1280 --height 800 \
  --scene raw --raw left.raw right.raw --disparities 128 --rounds 1 --warmups 0
```

`run.py` automatically runs reference accuracy comparisons and requires the unmodified matcher in ordinary matrices. Use `--timing-only` explicitly for isolated profiling without a cross-matcher comparison; per-frame projection and repeated-output checks remain enabled. Audit-only runs require the explicit audit comparator. Prior row/coordinate correctness distributions are retained in the main integration report. QEMU wall time is an emulation result; no native ARM or Pi 5 measurement is established.

[Review raw measurements, ELF identities, regression outputs and receipts](results/review/) contain 106 measured/audit trial records (78 repeated full-frame trials, 24 representative-image trials, and 4 reference coverage audits) and 141 projection correctness-frame reports, plus the focused regression runs. All new measurements use identity validation. The 12-trial small integration control and intentional finite and exact-specialization dump mutations also passed their expected positive/negative outcomes.
