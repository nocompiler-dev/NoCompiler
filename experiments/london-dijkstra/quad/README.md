# London Dijkstra four-way heap proof

The four-way heap patch saved **12.7% versus Blood** across 10,000
queries on Qualcomm AArch64 Linux under WSL2 with `trace=0`. See the
[native measurements and build steps](../README.md) and [raw samples](native/).
The proof targets the measured Rust and patched executables.

## Single-query theorem

[QueryFinal.lean](QueryFinal.lean) proves `London.Query.final_equiv` with
NoCompiler's `Rel.PartialEquivWithScratch` from this branch. The proof uses
Lean and NoCompiler's AArch64 Step, Exec and Rel.Run directly. It does
not invoke the certificate checker.

Both runs begin in the same machine state at 0x225850 after allocation
and reset, with tracing disabled. The comparison covers source setup,
the outer loop, stale keys, adjacency rows, path reconstruction and the
three result fields. The boundary at 0x225b48 precedes Instant.elapsed.
The observation includes PC, status, x8 (distance), x15 (settled count),
preserved registers and all memory outside entry-fixed scratch. The
stack exemption has size zero. `London.Query.completed` also proves
that both finished runs reach that boundary and that every protected
64-bit word agrees. Path entries and the distance, path length and
settled count stores must be protected by the I/O footprint.

[Query.lean](Query.lean) splits actual runs at six cuts and recurses on
the remaining length of the original run. The invariant relates heap
multiplicities, table records, saved registers and public memory.
[ResultSteps.lean](ResultSteps.lean) checks the final instructions,
including the two different predecessor addressing modes. Its Guard
requires safe accesses, finite distances for predecessor reads, public
output stores separate from the records and successful bounds and
assertion checks.

This is conditional partial equivalence. The caller supplies a Plan and
establishes Initial, PopsSafe, LookupSafe, RowsSafe, StackSafe and
Output.Safe. These cover the initial table reset, live node layout,
heap capacity, permissions, disjointness and valid accesses on reachable
prefixes. In particular the no-route assertion must not fire. There is
no proof here that a concrete benchmark invocation meets those contracts
or that the full machine runs terminate. The abstract termination proof
is separate. Allocation, reuse across queries, elapsed time, external
effects and the continuation remain outside the comparison.

## What Lean proves

* Heap.lean uses one-based memory, a parent function and key counts. During
  repair the current hole carries a ghost key. Each promotion preserves order
  and the counts after filling the hole. Pop returns the same minimum even
  when keys repeat. Insertion preserves the relation between layouts.
* Select.lean implements binary and four-way descent and the two upward
  repairs. Children of i in the new layout are 4i−2 through 4i+1. The last
  pair can include the old tail in slot n+1. Selecting that slot forces the
  stop condition. Theorems insert_same and extract_same cover the executable
  functional definitions without assuming a successful repair.
* Search.lean proves London.Quad.total_equiv for every graph mapping 32-bit
  node IDs to finite adjacency lists of 32-bit IDs and unsigned weights.
  Both searches terminate and agree on exit reason, the complete distance
  and predecessor table, and the sequence of settled predecessor/node words
  (stored in reverse order). The key comparison uses the unsigned packed
  distance and node ID. The distance sentinel is 0xffffffff. Relaxation uses
  a 64-bit sum. A strict improvement fits in 32 bits. The candidate ORs
  that sum with the shifted predecessor. The initial predecessor of an
  unreachable node is modeled as zero. No elapsed times are compared.
* Machine.lean uses NoCompiler AArch64 Step, Exec and Rel.Run for the two
  selection blocks. At 0x2258b8 the four keys are already in x1–x4 and
  the pair indices in x11 and x12. At 0x225a64 the first two keys and
  first index suffice. For n+1 below 2^64, all finished executions of
  the respective 9 and 3 instructions deliver the functional select4 index
  in x11 and its key in x1, preserving memory. Both blocks terminate.

* PopEquiv.lean and PushEquiv.lean compare the actual binary and four-way
  heap loops starting from related memories. They establish termination
  and the resulting order and multiplicities under their entry, capacity,
  permissions and size hypotheses. Pop also compares the extracted key.
* RelaxEquiv.lean compares branch outcomes and table stores. RelaxPush.lean
  derives insertion from the actual poststates of successful relaxation
  under the Space hypotheses. CSREquiv.lean covers row setup, edge loading
  and cursor advancement under local entry conditions.
* TableEquiv.lean covers source initialization, stale-key testing, the
  event word, one predecessor step and two distance loads. The readback
  theorem relates the two store layouts to 32-bit reads of the updated slot.

## NoCompiler observation boundary

Boundary.lean proves London.Tables.output_partial with the existing
NoCompiler.ISA.AArch64.Rel.PartialEquiv for either individual distance
load at 0x225a9c or 0x225b34. Both start with the same memory and the
64-bit value must fit in 32 bits. This theorem does not apply directly
when the high word holds a nonzero predecessor. For different input
memories, output_equiv compares the loaded result under a slot relation.

At the exit of initialization (0x225868), init_obstruction rules out
Rel.PartialEquiv for any precondition admitting a valid common entry
with a nonzero low 32-bit source ID and an observed source cost slot.
The original slot is zero and the new slot encodes the source in its high
word. retained_source shows that the obstruction persists at any later
observation relative to this entry if both slot values are retained.
This does not establish that either value survives program teardown.

Rel.Obs.Eq compares every read8 outside the entry-relative stack zone.
A logical free provides no automatic exemption. A whole-function proof
would need to establish equality there at its actual exit. It would also
need to connect multiple queries,
derive the local hypotheses, and account for allocation, calls and I/O.
Even with trace disabled, the benchmark writes elapsed time into each
record. Ignoring these fields in a benchmark comparison is a separate
observation policy. The abstract search starts from a fresh query.

## Replay

From the repository root, using the pinned Lean version and Python 3,
build the dependencies once.

```sh
(cd lean && lake build NoCompiler.ISA.AArch64.Rel.SoundStep \
  NoCompiler.ISA.AArch64.Model.HardwareSteps \
  NoCompiler.ISA.AArch64.Ext.Lemmas \
  NoCompiler.ISA.AArch64.Rel.Scratch)
cd experiments/london-dijkstra/quad
python3 verify.py
```

To compare the Lean code images with both measured ELFs, set build to the
directory containing a-rust. On AArch64 Linux with clang and GNU objcopy run

```sh
python3 patch_quad.py "$build"
python3 verify.py "$build/quad"
```

Use the parent README's upstream revision and Rust 1.100.0. To reproduce the
original hash, invoke rustc from london-routing with the relative source path
src/main.rs. The patch checks both the input and output SHA-256 values.
The verifier recompiles local proofs in a temporary directory, treats
warnings as errors and checks reported theorem dependencies against
propext, Classical.choice and Quot.sound.


The ELF checks run outside Lean. The script checks executable segment
mappings and inventories explicit instruction decode sites at the 87
changed word positions. Eight positions in quad are zero padding.
This inventory does not prove reachability or compose the local proofs.

## Entry-relative scratch contract

NoCompiler.ISA.AArch64.Rel.Scratch adds PartialEquivWithScratch.
Each range uses natural-number endpoints derived from the entry state.
Validity requires a nonwrapping end and separation from a caller-specified
I/O footprint for every admissible entry. The protectedByte lemma applies
outside the original dead stack zone. Both examples use a zero-byte zone.
scratch_empty_iff recovers the original PartialEquiv for an empty list.

ScratchProof.lean proves the contract at two boundaries.

* Tables.init_scratch covers 0x225850 to 0x225868. Only the two eight-byte
  source slots are private. TableEquiv.init_equiv gives their logical values.
* Pop.pop_scratch covers 0x22587c to 0x225910 including the short branch.
  Slots 1 through N+1 are private. A common initial heap must satisfy both
  orders. Pop.paired handles different layouts at entry and proves the
  remaining heaps still represent the same multiset. It compares x8, the
  preserved registers and additional untouched registers.

The caller must supply the actual I/O footprint, prove the entry conditions
and account for live registers and any later use of private data. The
continueWith lemma requires a separate proof of the continuation's
observations. Neither an external-effect trace for the region nor a
whole-query caller proof follows from exit equality. These contracts start
after allocation. No allocator behavior is assumed for freed memory.

## Edge update and back edge

RelaxScratch.lean proves a byte frame on each side through relaxation and
insertion. The original may modify the two target slots and heap slots
1 through N+1. The rewrite may modify one packed slot and its heap slots.
The separation hypotheses ensure the heap writes preserve both logical
fields. A failed improvement leaves both memories unchanged.

CSRJoin.lean uses the actual intermediate states of the region runs.
The join theorem gives existence and agreement on the next cursor and
the end-of-row decision. For a last edge, last_insert and last_skip
establish exitObs.EqScratch at 0x225870, heap correspondence and equality
of protected bytes. The observation includes x8 and preservedRegs with
a zero-byte stack exemption. The insertion case requires a validated
caller footprint covering both write sets. The two runs start at the
relaxation PCs with related cursor positions and memory. These theorems
still require the caller to establish the entry relations. The whole-row proof below composes these local results.

## CSR rows

CSRRow.lean proves row_scratch from the row prologue at 0x2259c4 for
both empty and nonempty rows. The input offsets and edge words agree
because they occupy protected bytes. CSRLoop.lean proves rows_equiv by
induction on the paired region runs. The next load positions follow
from the previous advance and the preserved packed input stride.

The scratch footprint stays fixed. The induction preserves the heap
relation, saved registers, equality outside scratch and the decoded
tables for every live node. Predecessors are compared for finite
distances. The proof derives the next relaxation comparison from this
table relation. The exit observation includes x8 and preservedRegs.

## Whole-region contracts

CSRSplit.lean checks instruction fetch agreement for each subdomain and
transports a prefix of a finished NoCompiler run to the corresponding
local code image. CSRWhole.lean derives the decomposition into edge
iterations and optional insertions by induction on the remaining edge
count. The caller no longer supplies this decomposition.

London.CSR.whole_row in CSRContract.lean compares two finished runs
from related states at 0x2259c4 to 0x225870. The common_row corollary
uses PartialEquivWithScratch for the same entry state. CSRBack.lean
verifies the reload of x28, copy of the heap size and empty-heap branch.
CSRRegion.lean uses the larger TableSteps images for that combined region.

* common_region proves PartialEquivWithScratch with x10, preservedRegs
  and no stack exemption. The restored x28 slot must be public at entry.
* region_equiv also allows distinct initial heaps and tables. It carries
  the decoded records and heap relation to the exit at 0x225a88 (empty)
  or 0x22587c (pop).
* region_pop connects this exit to a subsequent pair of pop runs given
  a nonempty heap and the HeapBounds allocation facts.

Conditions and SafeRow specify the remaining hypotheses. They include
the initial layout relation, valid row accesses, protected input bytes,
capacity and disjointness at reachable update points, and valid loads at
reachable edge boundaries. The common-entry corollaries require the same
memory to satisfy both layout invariants. The results are partial. A
finished run through the header implies a successful stack read, which
does not prove that an arbitrary entry can complete the run. Deriving
safety from allocation remains open. QueryLoop.lean uses these row
contracts in the outer search loop.
