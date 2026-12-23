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

## Path coverage from reset

**Level 3 is conditional.** The proof covers finite histories from reset that
satisfy the contracts below and reach either final caller block. It does not yet establish erasure for every concrete boot execution.

[Callers.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Callers.lean) proves
the argument setup and call to the shared wipe routine on both paths.
The public arguments at these blocks are as follows.

| Caller block | RSS target | Vector | MPU | Other input |
|---|---|---|---|---|
| `boot_platform_noimage` at `0x0c000444` | r6 | `0x0bf97000` | 0 | SP |
| `boot_platform_quit` at `0x0c000674` | r9 | 32-bit word at r8 | 1 | SP |

In particular, comparing the pointers in r8 alone would miss a difference
in the loaded vector. The caller theorem requires equal loaded values and
4-byte alignment. The two modes expose different MPU arguments. The
noninterference theorem compares runs with the same public arguments.

[Coverage.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Coverage.lean) follows
the reset handler, C startup, main, platform initialization, boot_go,
context_boot_go and both exit functions. It explores both outcomes of each
conditional branch. The checker requires a set of PCs containing reset
and closed under every modeled successor. An unclassified transfer or
decode failure outside the two proven blocks rejects the certificate.
The worklist has a fuel limit, but the closure theorem covers finite
paths of arbitrary length, including loops. Calls to the reset and error
handlers are classified as abnormal exits.

The reference run checked 1,566 locations. The script separately checks
four paths from reset to guard against a graph that only reaches errors.

| Path through the graph | Dispatch call | Destination block |
|---|---|---|
| Loader from platform initialization | `0x0c000894` | `0x0c000444` |
| Loader from main | `0x0c005476` | `0x0c000444` |
| Quit from main | `0x0c005406` | `0x0c000674` |
| Calls to boot_enc_load, boot_enc_set_key and boot_copy_region, then quit | `0x0c005406` | `0x0c000674` |

These are graph witnesses. No branch feasibility or successful update is
inferred from them. The Lean theorems `covered` and `route_sound` establish
the implications of successful checks. The checks on the local ELF run
in the Lean interpreter. The ELF itself is not embedded in a kernel proof.

### How the reset prefix connects to the wipe

**3.1. Control flow.** [Step.direct](../../lean/NoCompiler/ISA/Armv7EM/Model/Successors.lean)
proves that a modeled instruction step with a statically classified successor
lands at one of the predicted PCs under its execution conditions.
[Bridge.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Bridge.lean) checks these
predictions against the graph. `Trace.sound` turns a finite sequence of
instruction steps and contracted segments starting at `0x0c001fd8` into a
graph path. [IT.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/IT.lean)
proves the ITSTATE and halt effects of every successful base instruction.
`Prefix.sound` checks the proposed ITSTATE on every incoming edge, including
branches and instructions skipped under IT. Reset starts with ITSTATE zero.
External helpers must return running with ITSTATE zero.
[Platform.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Platform.lean)
defines successful steps for five checked instruction sites. CPSIE emits a
PRIMASK clear and the two MSPLIM writes emit their source operands. The
core state advances past these instructions. Both STMDB instructions store
r0 and r1 at r3 minus 8 and r3 minus 4 without writeback, subject to
alignment and write permission. At `0x0c0083e6`, r3 equals SP + 40, so
the eight bytes written start at SP + 32 and miss the saved LR at SP + 60.
The proof derives fallthrough, register and memory frame properties from
these steps.
The proof derives the IT conditions for the call, PUSH, SP adjustments,
POP and argument setup, and the running state at both caller blocks.

**3.2. Flash data.** The checker reads 14 little-endian literal words
from the ELF. `LoadedPool` requires the corresponding 56 bytes in data
memory at reset. Given a permission map that protects those bytes,
the proof propagates them through the prefix using the frame property
of each step or segment. This supplies the literals at the caller blocks.

**3.3. Calls and returns.** The model executes the call instructions and
checks six bodies, including `_stack_init`, `OBK_InitDHUK`,
`flash_area_close`, `HAL_GPIO_ReadPin`, `HAL_FLASH_OB_Lock` and
`flash_device_base`. The last two have eight and seven instructions
respectively. Given successful steps, `Body.sound` derives the return
and preservation contract, including the memory frame for the prefix
permissions. That frame allows writes to writable bytes. The GPIO proof covers both outcomes of IT NE and
derives the return and preservation contract for the six modeled steps.
It leaves the pin value unconstrained.
[Stack.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Stack.lean) checks the
BL, PUSH and POP layouts for `boot_platform_init`, `boot_go` and
`context_boot_go`. For each layout, `Layout.restore` derives the return
from the saved LR given the matching call and prologue, the correct SP
and an unchanged saved word.

[Frames.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Frames.lean) checks
incoming edges for each prologue and frame interior. `Prefix.sound`
derives the matching call and PUSH from the reset history at each POP.
It tracks the outer `boot_go` frame even inside `context_boot_go`.

[StackEffect.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/StackEffect.lean)
proves the SP changes used by the checker from the Thumb instruction
semantics. Each edge must account for the difference in annotated stack
depth. The induction in `Origin.advance` proves that adding the depth to
the current SP recovers the post-PUSH SP. The depth is zero at each POP.

| Function | Local allocation | Saved LR relative to SP after allocation |
|---|---:|---:|
| `boot_platform_init` | 36 bytes | +44 |
| `boot_go` | 40 bytes | +60 |
| `context_boot_go` | 404 bytes | +436 |

Inside the nested function the outer link is at +500 after allocation.
`Layout.separate` checks all four bytes of each active link against
SP-relative STR and STRD immediate offsets and nested PUSH writes.
`Avoids.word` derives preservation from the write range, including IT
skips.

[Aliases.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Aliases.lean)
checks register values of the form SP plus a constant. The ranges are
annotations for this image. `Aliases.advance` checks the defining ADD,
preservation through intermediate instructions and calls, and incoming
edges including counter loop back edges. `storeOK` checks the actual STR
or STM at each annotated destination. For example, r11 holds SP + 92 at
five stores in `context_boot_go`. The proof checks preservation through
predicated instructions on the way to the last store at `0x0c008352`.

[Fixed.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Fixed.lean)
tracks the startup literal `0x300258f8`, proves the conditional fallback
load is skipped and follows SP from the startup MOV. It also tracks
literal-based pointers through registers and calls. The checker converts
each known store address to an offset from the proven SP and checks
the bytes against every live saved link.

The reference audit counts ordinary store sites with a saved link live
across an edge. Each PC counts once even when both frames are live.

| Evidence for non-overlap with saved LR | Sites |
|---|---:|
| Direct SP-relative accesses and nested PUSH | 30 |
| Checked SP-derived register | 41 |
| Checked fixed address and absolute SP | 14 |
| Runtime address evidence still required | 19 |

These counts exclude helper bodies and platform instructions. They describe
static sites in the graph, independent of how often the code executes.

**3.4. Argument provenance.** [Provenance.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Provenance.lean)
checks the required register and memory facts across each graph edge.
[Decisions.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Decisions.lean)
specifies seven branch observations. At each visited gate, `Sources`
requires its bit to match Z. Unvisited bits can be chosen freely.
`routeEdge` checks all 128 assignments on each graph edge, eliminating
successors only when the decoded branch semantics justify it.
`Boot.loader_iff` derives the exit from those bits. The exit SP is the
startup value minus 312 bytes for early loader entry, 264 for late
loader entry and 352 for application entry.

The application vector comes from the literal `0x0c018400` at
`0x0c005454` or the sum of r0 and r3 at `0x0c005482`. `Sources`
records the selected alternative and any operands, the table pointer
read from `0x3002000c` and the RSS entry read at table offset 24
(loader) or 20 (application). For example,
the proof follows the application vector through r6 into the aligned slot
at `0x3002021c`. It proves that a later write at `0x30020000` preserves
the slot, which the quit block reloads before the wipe.

**3.5. Composition.** [Boot.lean](../../lean/Tests/ISA/Armv7EM/OEMiRoT/Boot.lean)
derives the caller preconditions from an accepted audit and a `Boot`
history. `boot_zeroization` proves termination from that caller block and
the handoff result above. `boot_noninterference` allows different routes
with equal `release` values (mode, RSS target, selected vector and SP).
`boot_noninterference_inputs` instead takes equal branch observations,
equal RSS targets and, for application entry, equal vector source choices
and operands. It derives agreement of the mode, vector and SP.
`liftSuffix` transfers the proof to the linked image by checking every
instruction fetch used by the caller and wipe proofs.

### Remaining obligations

* Show that every normal boot reaching RSS admits such a history. Other
  helpers, including three indirect BLX sites, still require a return to
  LR, a running state with ITSTATE zero, register preservation as specified
  by `Stable`, and a memory frame.
  `Returned.of_verified` supports verified callees. Hidden handoffs inside
  summarized bodies must be excluded. Helpers must
  preserve active saved links and the live vector slot even where the
  permission map allows writes. The 19 unresolved ordinary store sites
  must avoid active saved links.
* Justify successful privileged execution of the five platform sites on
  the device. The model records control writes without enforcing MSPLIM,
  delivering interrupts or modeling faults.
* Establish the initial data mapping, permissions, clear ITSTATE at reset
  and distinct RSS target on the device. Show that
  the seven branch observations, RSS target and application vector
  sources follow from public boot inputs. A secret-dependent choice of mode would
  be visible in r1. Termination from reset is also outside the theorem.

## Reproduce

From the repository root, run the proof and optionally check a local ELF.

```sh
cd lean
lake build Tests.ISA.Armv7EM.OEMiRoT.Regression
lake env lean --run scripts/check-oemirot.lean /path/to/OEMiROT_Boot.elf
```

The reference build was `h533-prod`, based on
[STM32CubeH5 boot_hal.c at b76036d](https://github.com/STMicroelectronics/STM32CubeH5/blob/b76036df4a3e88d5ffc41de6b348751c89770d36/Projects/NUCLEO-H533RE/Applications/ROT/OEMiROT_Boot/Src/boot_hal.c).
Its ELF SHA-256 was
`eb1bd5fb49cc358fc43adbf87aab21da0ad83e50edb600df93dfae79f622faa3`.
The script checks the Thumb reset vector and ELF entry, then compares six
file-backed executable spans against the proof image. All ranges are
half-open and use linked virtual addresses.

| Content | Spans |
|---|---|
| Jump and wipe | `0x0c0003dc–0x0c00040a`, `0x0c0004b8–0x0c0004d0` |
| Loader setup and literals | `0x0c000444–0x0c000450`, `0x0c000470–0x0c000478` |
| Quit setup and literal | `0x0c000674–0x0c000682`, `0x0c0006bc–0x0c0006c0` |

The instruction proofs use padding between spans. The graph reads from
the actual ELF. A matching ELF can differ elsewhere.

## Scope

The model assumes uninterrupted execution. The reset prefix uses a
permission map protecting the literal pool. The caller and wipe proofs
permit all memory accesses.
The proof does not establish MPU or TrustZone permissions, verify the destination
service, or model resets, fault paths, physical remanence, timing, peripherals
or RSS execution. Flags and memory outside the range are unobserved.
The theorem neither tracks individual key copies nor establishes that all
temporary secrets were inside the observed state. Long-term key storage and
cryptographic operations are outside this proof.
