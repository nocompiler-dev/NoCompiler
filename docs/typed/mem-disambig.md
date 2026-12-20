# Verified memory disambiguation

The typed checker proves, for each load and store of an accepted RV64 function, which held
capability the access lies in. `nocompiler safe check --mem-regions FILE` exports that as
per-instruction metadata. A processor can use it to skip a memory-dependence stall when a load
and an older store provably touch different bytes. The first consumer is a patch to the CVA6
load/store unit (`experiments/mem-disambig/`).

## The metadata

```
nocompiler safe check f.s --image linked.elf --mem-regions f.regions.json
```

```json
{
  "format": "nocompiler mem-regions v0",
  "functions": [{
    "name": "fir", "entry": "0x11178", "size": 72,
    "regions": [
      {"region": 1, "origin": "entry", "clause": 0, "cap": 1, "capability": "p0 |-> bytes[4*x3] rw", "exclusive": true},
      {"region": 2, "origin": "entry", "clause": 2, "cap": 3, "capability": "p2 |-> bytes[4*x4] ro", "exclusive": false},
      {"region": 3, "origin": "entry", "clause": 1, "cap": 2, "capability": "p1 |-> bytes[4*x3 + 4*x4] ro", "exclusive": false}],
    "accesses": [
      {"pc": "0x11190", "offset": 24, "operation": "store", "width": 4, "region": 1, "disjoint_regions": [2, 3]},
      {"pc": "0x111b0", "offset": 56, "operation": "load",  "width": 4, "region": 2, "disjoint_regions": [1]},
      {"pc": "0x111b4", "offset": 60, "operation": "load",  "width": 4, "region": 3, "disjoint_regions": [1]}]
  }]
}
```

A **region** is the root of a capability identity, with one footprint per activation (from the
function's entry to its return):

| origin   | what                                                   | footprint fixed at |
|----------|--------------------------------------------------------|--------------------|
| `entry`  | a `borrow`/`take` clause of the signature (`clause` = index among borrow, then take) | the entry |
| `static` | a read-only data symbol                                | the entry          |
| `frame`  | an address-taken range of the frame                    | the prologue       |
| `slots`  | the save slots (`sp`-relative `ld`/`sd`)               | the prologue       |

Every capability the checker holds later with the same identity refines its root: same identity,
a smaller footprint (`CapRefines`, `FpRefines`). So an access proved to lie in capability `#i`
at any point lies in root `i`. Two different regions share no byte when either is exclusive (`rw`):

- entry and static roots: `CapsSep` at the entry;
- a frame range against the others: `CapsSep` at the prologue, and the stack rule (`CapsIn`)
  for the entry roots;
- the save slots: the frame layout (`Fn.check`: slots and address-taken ranges are pairwise
  disjoint), and the stack rule.

`disjoint_regions` lists them. Since every store goes through an exclusive capability, a store
and any access in a different region are disjoint.

An access gets no region (`null`) when its capability was given by a callee: such a capability
is created afresh on every visit of the call (malloc in a loop), so it has no fixed footprint. It
also gets none when two visits of the instruction found different capabilities. Hardware treats
an access without a region as it treats any unverified access.

## What the metadata assumes

The claims hold for **one activation** of a function that:

- is entered at its entry with its precondition (the caller's obligation, as for every typed
  result), and whose callees meet their contracts;
- shares no region with another hart or a device during the activation (single core, no DMA
  into the regions, no MMIO in them);
- has no other virtual mapping of the same physical bytes: the regions are virtual address
  ranges. CVA6 compares page offsets, which do not change under translation, but a disjointness
  claim about virtual ranges says nothing about aliases. The experiment runs in M-mode without
  translation.

Fences, atomics and the cache-maintenance operations are outside the RV64 typed profile, so a
verified function has none. A store or load without a region keeps every ordering check.

## The hardware rule (CVA6)

`experiments/mem-disambig/cva6/cva6-vmd.patch` against openhwgroup/cva6 (`cva6.commit`):

- **Region table** (`rtl/vmd_table.sv`): from an issued instruction's PC, the verified function
  it lies in, whether it is that function's entry, and the region tag of its access (4 bits, 0 =
  none). The simulation loads it with `+vmd_table=FILE` (`tools/vmd.py table`); an FPGA build
  would initialise the same RAM.
- **Activation epoch** (issue stage): a counter that changes whenever an issued instruction lies
  in a different function (or none) than the previous issued one, or is a function entry. A
  boundary between two correct-path instructions lies between them in issue order, so two
  accesses with the same epoch belong to one activation. Wrong-path instructions only add
  changes. The counter (5 bits) is wider than the instructions in flight (8 scoreboard
  entries), so no in-flight access sees it wrap.
- **Tags in the LSU**: each load and store carries its tag and epoch (`fu_data_t`,
  `lsu_ctrl_t`). A store enters the store buffer with its tag only if its epoch is the current
  one. When the epoch changes, every tag in the buffer is cleared.
- **The check** (`store_buffer.sv`): a load whose page offset matches a buffered store waits
  until it drains, as before, **unless** both carry nonzero tags, the tags differ, and the load's
  epoch is the current one. Without a table every tag is 0 and the core behaves as unpatched.

## The experiment

`experiments/mem-disambig/run.sh` runs the pipeline end to end:

1. `nocompiler compile` builds `kernels/kernels.c` (copy, FIR, 16×16 matmul with B transposed,
   3-tap blur, prefix sum) and the checker accepts each kernel. FIR and matmul use the
   hand-corrected annotations in `kernels/fir.s` and `kernels/matmul.s`. `--mem-regions` exports
   the regions: every load and store of the five kernels gets one.
2. `bench/` links **the same object** into a bare-metal program. `tools/vmd.py same-bytes`
   checks each kernel's bytes against the checked ELF.
3. The Verilator model (`cva6/build.sh`: CVA6 `profile_perf64_axi`, HPDcache, a behavioral AXI
   memory in `cva6/tb/`) runs the program without and with the table. The buffers either share
   their page offsets (skew 0) or not (skew 0x800). The run reports each kernel's cycles (second,
   warm run), the cycles loads waited on the store buffer, and a checksum of the output, which
   must be equal.

### Results (2026-12-20)

Cycles of the warm run. "Base" has no table, which is the unpatched behavior since every tag is 0.
"Tags" uses the exported regions. Memory latency is 20 cycles; HPDcache is write-back.

| kernel     | skew 0: base | skew 0: tags | skew 0x800: base | skew 0x800: tags |
|------------|-------------:|-------------:|-----------------:|-----------------:|
| copy_words |        2 114 |        2 114 |            2 597 |            2 597 |
| fir        |       32 062 |       32 062 |           32 094 |           32 094 |
| matmul     |       16 204 |       16 204 |           16 210 |           16 210 |
| blur3      |       25 896 |   **20 520** |           20 495 |           20 495 |
| prefix     |        2 600 |        2 600 |            2 601 |            2 601 |

Over the whole program at skew 0, loads waited on the store buffer for 7 359 cycles without tags
and 189 with them. The output checksum is the same in all four runs.

The tags recover blur3's loss to page-offset aliasing (−20.8%). That is the speed the kernel has
when its buffers happen not to alias (skew 0x800), reached without changing the data layout. The
other kernels gain nothing here. CVA6 compares 8-byte words of the page offset, and in them a
store's word is never a later load's word (copy, prefix), or stores are rare (FIR, matmul).
blur3 stores bytes, so `out[i]` shares its word with `in[i+1..i+2]` when the buffers alias.

## Status

Done: the export (`--mem-regions`) and its tests, the CVA6 patch, the testbench, and the
measurement. The Lean statement of the metadata's soundness (`Fn.check c = true` implies that
every access at an instruction with region `i` lies in root `i` of the activation's entry
valuation) is not written yet. It needs a root invariant carried through every step rule next to
`CapsSep` (`ISA/RV64/Typed/Checker/Soundness.lean`). Until then the regions come from the Rust
checker, which is trusted for this claim only.
