# Verified secret erasure at the OEMiRoT handoff

The [H533 proof](../../lean/Tests/ISA/Armv7EM/OEMiRoT.lean) starts at
`boot_jump_to_RSS` in a linked NUCLEO-H533RE image. It ends immediately before
the **second** `bx r7`. Both passes execute the same instructions. On the first
pass r7 points back to the entry. On the second it holds the supplied RSS
target. Stopping at the first branch would miss the second wipe and the final
argument shuffle.

## What Lean proves

* `zeroization` proves that every modeled execution from `Entry` reaches the
  boundary without getting stuck. Every byte in `[0x30020000, 0x30034000)`
  is zero, including the old stack in that range. The theorem also specifies
  the final register values below.
* `noninterference` compares two executions of the same image. The initial
  contents of the entire wipe range and r4–r12 and LR can differ arbitrarily.
  Both runs reach the same PC with identical r0–r14 and identical bytes
  throughout the range. A regression example supplies different values in
  r4 and at both ends of the range.

| At the second branch | Value |
|---|---|
| r0 | Entry r2, vector table argument |
| r1 | Entry r3, MPU argument |
| r7 | Entry r1, RSS target |
| SP | Entry SP |
| r2–r6, r8–r12, LR | Zero |
| PC | `0x0c000408` |

The entry PC is `0x0c0003dc`, the machine is running outside an IT block,
and r0 is `0x0c0003dd`. The two memory words at `0x0c0004c8` and
`0x0c0004cc` hold the start and exclusive end addresses above.
The RSS target must differ from the self pointer. Its validity and the
public nature of r1–r3 and SP are caller obligations. For example, the
proof permits a secret in r4, but a secret passed in r2 would reach r0.

The [instruction proofs](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Steps.lean)
use the Thumb decoder and `Step` with the base profile and `Perm32.top`.
Instruction fetch uses an immutable code image. Data loads use the state
memory. The loop invariant tracks a growing zero prefix, preserves the
literals needed on re-entry and rules out address wrap. Each pass writes
20,480 words. [Erasure.of_post](../../lean/NoCompiler/ISA/Armv7EM/Rel/Erasure.lean)
derives the two-run guarantee from the single-run result using `Core.Exec`.
The observation predicates are independent of the ABI stack exclusions.

## Reproduce

From the repository root, run the proof and optionally check a local ELF.

```sh
cd lean
lake build Tests.ISA.Armv7EM.OEMiRoT
lake env lean --run scripts/check-oemirot.lean /path/to/OEMiROT_Boot.elf
```

The reference build was `h533-prod`, based on
[STM32CubeH5 boot_hal.c at b76036d](https://github.com/STMicroelectronics/STM32CubeH5/blob/b76036df4a3e88d5ffc41de6b348751c89770d36/Projects/NUCLEO-H533RE/Applications/ROT/OEMiROT_Boot/Src/boot_hal.c).
Its ELF SHA-256 was
`eb1bd5fb49cc358fc43adbf87aab21da0ad83e50edb600df93dfae79f622faa3`.
The ELF check compares file-backed executable bytes at linked virtual
addresses `[0x0c0003dc, 0x0c00040a)` and `[0x0c0004b8, 0x0c0004d0)`
against the proof image, including the two literals. The unused gap is
padded in Lean and skipped in the comparison. The check is a separate
runtime comparison. The theorem is about the embedded spans. A matching
file can differ elsewhere.

## Scope

This is a handoff proof (level 2 in the erasure plan). The reference
disassembly has direct calls at `0x0c00044c` and `0x0c00067e`. To establish
path coverage, prove that every normal boot exit passes through this
entry with its assumptions satisfied, including the public-input relation
across runs. Counting direct calls alone cannot establish that.

The model assumes uninterrupted execution and permits all memory accesses.
It does not establish MPU or TrustZone permissions, verify the destination
service, or model resets, fault paths, physical remanence, timing, peripherals
or RSS execution. Flags and memory outside the range are unobserved.
The theorem neither tracks individual key copies nor establishes that all
temporary secrets were inside the observed state. Long-term key storage and
cryptographic operations are outside this proof.
