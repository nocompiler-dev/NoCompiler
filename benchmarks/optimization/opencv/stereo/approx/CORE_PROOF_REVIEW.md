# Core proof review and StereoBM conditional machine loops

## Result

The integrated independent proof branch establishes the stronger conditional decoded-loop theorem for both actual short-SAD clones. See [BMSadLoop.lean](../BMSadLoop.lean), [clone A certificate](../certs/bm_short_a.lean), [clone B certificate](../certs/bm_short_b.lean) and the detailed [experiment report](../EXPERIMENTS.md). The `elf_loop_equiv` theorems compose complete decoded iterations for any finite fuel, stop at the same PC, and compare memory, GPRs, condition flags, FPSR and vector state except scratch v17/v19/v20. They include prefix loads, UABD, ring store, SAD writeback, counter and pointer increments, compare, backedge and fallthrough padding. The per-head `LoopValid` contract requires concrete loaded SAD/delta bounds, read/write permissions and ring/SAD separation at each reached original head. Caller initialization and preservation, future-input/code separation, surrounding-function exit liveness of scratch registers and formal `Step`/`Reach` linkage remain obligations. The standard Lean axiom reports contain only propext, Classical.choice and Quot.sound. The fail-closed `verify_bm.sh` binds complete arrays to the actual original and patched ELFs and verifies bytes outside both windows.

The complementary relational proof below checks the arithmetic against the existing typed `Run`/symbolic framework.

The short StereoBM SIMD arithmetic from two actual AArch64 clones now has a conditional `Run` equivalence theorem in [BMSadSlice.lean](BMSadSlice.lean), using the existing typed AArch64 semantics and `Gen.explore_sound`. It proves equality of all 16 output SAD lanes in `v18` (lower eight) and `v16` (upper eight) from the same concrete entry state. The arithmetic regions start at `0x165cdc` and `0x166ffc`. Each original consists of eight instructions (unsigned widening, unsigned saturating addition, signed widening, signed saturating subtraction); each patch uses four (`USUBL`, `USUBL2`, two `ADD`). The result is exact under the stated bounds.

* Both runs enter at the actual arithmetic address with running status and aligned return address.
* Every previous horizontal SAD is at most 1302. Every entering and leaving absolute-difference byte is at most 62. These are the short-SAD limits with `preFilterCap ≤ 31` and horizontal support ≤21. The old unsigned sum is at most 1364; the signed subtract cannot saturate. The patched 16-bit modular update therefore equals the original result.
* `sadWindowUpdate` proves preservation of the bound when replacing the outgoing member of a mathematical rolling window with a bounded incoming member. An actual loop invariant connecting concrete memory to this mathematical window is still an obligation.
* `verify_bm_words.py` checks both actual ELF code arrays and reports the SHA256 of each ELF. It audits all 13 words of each suffix but the theorem covers only the arithmetic (eight versus four words). The original and BM ELF hashes match the pinned benchmark binaries. Substituting the original for the patch fails the byte check. [Byte audit](results/review-bm-words.txt), [negative check](results/review-bm-words-negative.txt)

The machine theorem's symbolic exploration checks use kernel reduction. Two bit-vector sublemmas use Lean's standard native `bv_decide` reflection, listed by `#print axioms`; the theorem has no `sorryAx`. It is a local machine theorem, not an ELF deployment receipt. Full suffix verification using `ExactVec.check` with both branch exits, all general registers and live vector halves failed to establish memory/equality of packed SAD outputs. The diagnostic `suffixAttempt` is retained, including its explicit candidate-lane equality hypotheses. Stronger search also failed to finish within practical time. That historical automatic proof attempt did not discharge stores, branch/counter live-outs or separation. The direct decoded-loop theorem above now covers writeback, control and conditional separation; the caller invariant and trace linkage remain open. [Rejected check output](results/review-bm-suffix-rejected.txt) The preceding loads and the `UABD` instruction were preserved byte-for-byte by the patch.

## Reusable core changes and tests

* Added unsigned vector absolute difference to the existing SIMD same-width symbolic lift. Proofs connect its interpreter and concrete lane semantics, with no vendored ISA semantic changes. `USUBL` and `USUBL2` already had sound lifts.
* `Tests.Rel.A64Uabd` checks all 16 symbolic lanes of the actual `UABD` instruction word. The required QEMU differential oracle compares all vector registers and FPSR for 192 states of the actual `UABD`/`USUBL`/`USUBL2` words. [SAD oracle](results/review-sad-oracle.txt)
* Added zero-tolerance and tight positive-tolerance rejection beside the existing positive FP32 four-lane division certificate. All three FDIV Lean checks passed. The required AArch64 FP oracle passed 2120 instruction/state cases plus 222 width conversions, and both AArch64 decoder oracle tests passed. [FP oracle](results/review-vfp-oracle.txt), [decoder oracle](results/review-decode-oracle.txt)
* OpenCV-specific subpixel buckets and projection constants now reside in `SubpixelBounds.lean` and `ProjectionBounds.lean`. Generic min-plus and margin reasoning remains in core `IntegerBounds.lean`. Existing `Diff.recipCongr` already addresses same-precision direct division versus reciprocal multiplication. The additional mixed-precision error budget is application-local and is not integrated into the machine checker.

## Projection scope

The actual four-lane `project4_exact` versus `project4_approx` (binary64 intermediate versus binary32 reciprocal/multiply) proof was attempted with four individually specified outputs, finite binary32 numerators in [-1296,1296], denominators in [10,2560] and a 0.0001 absolute tolerance. The checker rejected at stage 1 after 2.5 seconds, leaving status `unknown` and `optimization_verified=false`. [Rejected receipt](results/review-project-mixed.json)

The existing positive binary32 direct-division versus binary32 reciprocal/multiply certificate is narrower. The benchmark-side analytic bound covers the mixed-precision calculation under the declared input contract, while the empirical full-frame comparisons exercise the actual row binary. The independent actual `project_row64` versus `project_row32` ELF-symbol attempt with trip bound 2592 and multiple four rejected at inference (zero cuts). The row emits interleaved XYZ (three outputs for each iteration), which the current single-output-per-element map contract cannot represent directly. Full mixed-precision row binary verification has not been established. No machine proof claims the measured OpenCV-to-specialized-row difference.

## Quantized 3WAY conditional decisions

`../integrated/AggregationBounds.lean` adds checked lemmas for the inclusive uniqueness threshold at ratio 10 (cross-multiplied margin greater than `190E`), strict right-map collision ranking (cost margin greater than `2E`), and `../integrated/SelectionMargins.lean` proves subpixel interpolation numerator/denominator error (`36E` and `8E`). Margins of `44E` around ±denominator preserve the offset bucket used in floor/ceil decisions. These are conditional statements for matching candidate indices and bounded selected costs. A full LRC guarantee additionally requires unchanged winner and uniqueness candidates and all right-map collision assignments. A tie or changing integer winner invalidates the margin argument. They do not provide a universal disparity or depth error guarantee for the byte aggregation. No machine-level certificate of its complete recurrence or selection loop is claimed.

## Reproduce

From the stereo `approx` directory, use the pinned AArch64 OpenCV and existing BM patch, and the built projection library.

```sh
STEREO_WORK=/path/to/stereo-work NOCOMPILER=/path/to/nocompiler ./review_core_proofs.sh
```

Run `../verify_bm.sh` for the complete conditional decoder/ELF theorem replay. The core script requires the Lean regressions, the three local theorem files, the ELF byte audit, and the AArch64 QEMU/decoder oracles to pass. The mixed-precision four-output proof is explicitly optional and records its rejection. Set `TRY_BM_SUFFIX=1` to additionally attempt the whole suffix, within a bounded timeout. All evidence here distinguishes software-model/QEMU verification from physical ARM measurements.
