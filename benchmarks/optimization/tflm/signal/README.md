# TFLM signal functions with calls (AArch64 `libtflm.so`) — same-callee call rule

`libtflm.so`: TFLM dfa2fe57, built by agent L (`~/work/tflm/out/libtflm.so`, release, -O3 -fPIC, sha256
`c1827378b8f59151f1a83f6ad163bd86ba3bd2630693bbf391ae893f583d74ee`). micro_speech profile (L, qemu instruction
counts): `Sqrt32` 4.9% (it calls `MostSignificantBit32` through the PLT).

## Sqrt32

`tflite::tflm_signal::Sqrt32(unsigned)` (0x10bc38, 140 bytes) calls `MostSignificantBit32@plt`, then runs a
bit-by-bit square-root loop. The candidate ([candidates/Sqrt32_subs.s](candidates/Sqrt32_subs.s)) changes only
the loop: it compares with `subs` and selects the new remainder and root with `csel`, so each loop-carried
chain is add → subs → csel. The original's is add → cmp → csel → add/sub. Same instruction count (9 per
iteration), same bytes outside the loop.

| | insns/iter | a78ae | a76 | neoverse-n1 |
| --- | --- | --- | --- | --- |
| original | 9 | 5.00 | 5.00 | 5.00 |
| candidate | 9 | 3.00 | 3.00 | 3.00 |

llvm-mca 23 estimates of the loop body (`../../gstreamer/scripts/mca.py FILE .LSqrt32_4c .LSqrt32_70`), not
measured speed. The loop runs up to 16 times per call.

Proof:

```
python3 ../../gstreamer/scripts/patch.py libtflm.so PATCHED.so 0x10bc38 0x8c candidates/Sqrt32_subs.s
nocompiler equiv prove libtflm.so PATCHED.so --function _ZN6tflite11tflm_signal6Sqrt32Ej --in-place \
  --cert certs/Sqrt32_subs.rel --strategy path
```

Result: `proved`, route in-place, L2. Theorems `RelCheck.deployed_equiv` (function) and `RelCheck.in_place`
(the rest of the file unchanged). Patched sha256 `542628a0ee12d2eb62de922662a9cfecb378344c824199e2ff9f26a9af360d55`.
Kernel check 75 s.

- The call is stepped over by the same-callee rule (`same 0x12dcc0`, the PLT stub). Its hypotheses are in the
  theorem and the report:
  - `sameCallee`: the call is the same function of the registers (but x30) and memory on both sides;
  - `frame@0x10bc50`: the call returning to 0x10bc50 keeps x19–x29, sp and the caller's 32-byte frame (the
    AAPCS64 callee contract).
- Other hypotheses: the L2 relocation ones (`hL`, `hR`, `xL`, `xR`).
- Axioms: `propext`, `Classical.choice`, `Quot.sound` and `native_decide` auxiliaries.
- The certificate has one hand-written cut at the loop head: counter, root, bit and remainder equal, plus
  the frame slots holding the entry x29/x30/x19. Rust inference gives no cut here, because its sampler does not
  run the PLT call.
- Stage 1 (the interpreted checker) took about 10 minutes; `REL_STAGE1_NOCHECK=1` leaves the decision to
  Stage 2's compiled check.

Test: [harness/run.sh](harness/run.sh) builds both versions (the PLT call redirected to a C `msb32`) and
compares them under qemu-aarch64. `ALL=1` covers all 2^32 inputs: 0 differ.
