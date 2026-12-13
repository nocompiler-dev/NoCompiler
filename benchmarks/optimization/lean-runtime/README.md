# Lean 4 runtime (libleanshared.so, AArch64, Lean 4.35.0)

Goal: faster functions of the Lean runtime itself, proved equivalent and bound in place, ranked by a
real NoCompiler profile.

## Profile (what the checker spends its time on)

`gdb` stack samples (all threads, every 2 s, 198 samples) of the compiled Stage 1 check of
`instDecidableEqROp` (`equiv prove … --strategy path --infer rust`, libncself.so pair of
benchmarks/optimization/nocompiler-self). Raw samples: `profile_stage1_samples.txt`. Innermost frame of the busy
thread:

| samples | function | library |
|---:|---|---|
| 104 | `NoCompiler.Rel.instDecidableEqTm.decEq` | the checker (libnocompiler) |
| 18 | `List.filterTR.loop` in `closeAtoms` | the checker |
| ~30 | malloc / free / `_int_free` / `mi_free` / `lean_alloc_small_object_core` | libc, runtime |
| ~20 | GMP (`__gmpz_*`, `lean_nat_pow`, `lean_nat_big_add`, `l_BitVec_add`) | runtime, from `BitVec` on `Nat` |

No leaf runtime function (`lean_utf8_strlen`, `lean_utf8_n_strlen`, `lean_uint64_mix_hash`,
`lean_object_byte_size`, …) appears in any sample.

## Leaf functions (`leaf_survey.py`, `leaf_functions.tsv`)

53 exported `lean_*` functions of at most 4 KiB with no call and no branch out of the function. Most are
getters of a constant; the loops are `lean_utf8_strlen`, `lean_utf8_n_strlen`, `lean_string_utf8_get_fast_cold`,
`lean_string_is_valid_pos`, `lean_object_byte_size`.

## lean_utf8_n_strlen: a branch-free byte length (not a speedup)

`utf8_n_strlen_clz.s`: the lead byte's length from its leading one bits (`mvn`, `lsl`, `clz`,
`csinc`) instead of the original's compare chain. Differential test (`test_utf8.c`, the original's
instructions in `orig_utf8_n_strlen.s`, qemu-aarch64): 2,393,216 cases (every 1- and 2-byte string, n = 0..2,
two paddings; 2,000,000 random buffers), 0 mismatches.

llvm-mca (cortex-a78ae, one loop iteration as straight-line code, `mca/`): original 2-byte lead RThroughput
2.0, 4-byte 3.0, candidate 2.5. The candidate makes the next position depend on the loaded byte
(load, `mvn`, `lsl`, `clz`, `sub`, `cmp`, `csinc`, `add`: about 11 cycles per character), while the
original's predicted branches leave only the `add` in the loop-carried chain. It is faster only on text whose byte
lengths the branch predictor cannot follow, so it is not proposed as an optimization.

Proof attempt (function level, `equiv prove libleanshared.so:lean_utf8_n_strlen CAND.so:lean_utf8_n_strlen
--strategy path --infer rust`): no result within 30 min (timeout 1800 s, 0.8 GB); the run had not left the
Rust certificate search (no Stage 1 module written). Not pursued further, since the candidate is not a speedup.
