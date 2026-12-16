import NoCompiler.ISA.AArch64.Rel.Lemmas
import Arm64.Trusted.ISA.Decode
import Arm64.Trusted.ISA.Eval
import Std.Tactic.BVDecide

/-! Memory effect of one eight-cell block of `CostmapLayer::updateWithMax`.
    The guarded NEON candidate's body at 0xfd87c:0xfd89c reads the two
    rows and writes the same byte values as eight scalar conditional stores.
    The theorem compares byte values and states the span permissions and
    read-after-write separation used by the block. -/
namespace Nav2.MergeEight
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private def mergeByte (master layer : BitVec 8) : BitVec 8 :=
  if layer == 255#8 then master
  else if master == 255#8 || master.ult layer then layer else master

private def scalarBytes (master layer : BitVec 128) : BitVec 128 :=
  zipSimdLanes false 8 master layer (fun m l => (mergeByte (m.truncate 8) (l.truncate 8)).zeroExtend 128)

private theorem maxLane (a b : BitVec 128) :
    intToSimdLane 8 (max (simdLaneUInt 8 a) (simdLaneUInt 8 b)) =
    (if (a.truncate 8).ult (b.truncate 8) then b.truncate 8 else a.truncate 8).zeroExtend 128 := by
  have mask (x : BitVec 128) : (x &&& 255#128) = (x.truncate 8).zeroExtend 128 := by
    bv_decide
  have uint (x : BitVec 128) : simdLaneUInt 8 x = Int.ofNat (x.truncate 8).toNat := by
    change Int.ofNat (x &&& 255#128).toNat = _
    rw [mask]
    simp <;> omega
  have lane (x : BitVec 8) :
      intToSimdLane 8 (Int.ofNat x.toNat) = x.zeroExtend 128 := by
    have bound : (Int.ofNat x.toNat) < 340282366920938463463374607431768211456 := by
      change (x.toNat : Int) < _
      have hx := x.isLt
      omega
    have modEq := Int.emod_eq_of_lt (show 0 ≤ Int.ofNat x.toNat by exact Int.natCast_nonneg _) bound
    change (↑x.toNat : Int) % 340282366920938463463374607431768211456 = ↑x.toNat at modEq
    simp [intToSimdLane, BitVec.ofInt, mask, modEq]
    apply congrArg (BitVec.setWidth 128)
    apply BitVec.eq_of_toNat_eq
    simpa using x.isLt
  rw [uint, uint]
  split
  · rename_i h
    have lt : Int.ofNat (a.truncate 8).toNat ≤ Int.ofNat (b.truncate 8).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at h
      change (↑(a.truncate 8).toNat : Int) ≤ ↑(b.truncate 8).toNat
      omega
    rw [Int.max_eq_right lt, lane]
  · rename_i h
    have le : Int.ofNat (b.truncate 8).toNat ≤ Int.ofNat (a.truncate 8).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at h
      change (↑(b.truncate 8).toNat : Int) ≤ ↑(a.truncate 8).toNat
      omega
    rw [Int.max_eq_left le, lane]

private def ones : BitVec 128 := 0x0101010101010101
private def plusOne (v : BitVec 128) := zipSimdLanes false 8 v ones (· + ·)
private def minusOne (v : BitVec 128) := zipSimdLanes false 8 v ones (· - ·)
private def maximum (l m : BitVec 128) :=
  zipSimdLanes false 8 l m (fun a b => intToSimdLane 8 (max (simdLaneUInt 8 a) (simdLaneUInt 8 b)))

private theorem packed (layer master : BitVec 128) :
    minusOne (maximum (plusOne layer) (plusOne master)) = scalarBytes master layer := by
  simp (config := { ground := true }) [minusOne, maximum, plusOne, ones, maxLane,
    scalarBytes, mergeByte, zipSimdLanes, getSimdLane]
  bv_decide

private theorem movi (s : State) :
    step s 0x0f00e422 = (s.writeVReg128 2 ones).advancePC := rfl
private theorem addLayer (s : State) :
    step s 0x0e228400 = (s.writeVReg128 0 (zipSimdLanes false 8 (s.readVReg128 0)
      (s.readVReg128 2) (· + ·))).advancePC := rfl
private theorem addMaster (s : State) :
    step s 0x0e228421 = (s.writeVReg128 1 (zipSimdLanes false 8 (s.readVReg128 1)
      (s.readVReg128 2) (· + ·))).advancePC := rfl
private theorem umax (s : State) :
    step s 0x2e216400 = (s.writeVReg128 0 (maximum (s.readVReg128 0) (s.readVReg128 1))).advancePC := rfl
private theorem sub (s : State) :
    step s 0x2e228400 = (s.writeVReg128 0 (zipSimdLanes false 8 (s.readVReg128 0)
      (s.readVReg128 2) (· - ·))).advancePC := rfl

theorem decodedMerge (s : State) :
    let t := ([0x0f00e422, 0x0e228400, 0x0e228421, 0x2e216400, 0x2e228400] : List (BitVec 32)).foldl step s
    t.readVReg128 0 = scalarBytes (s.readVReg128 1) (s.readVReg128 0) := by
  simp only [List.foldl_cons, List.foldl_nil, movi, addLayer, addMaster, umax, sub]
  change minusOne (maximum (plusOne (s.readVReg128 0)) (plusOne (s.readVReg128 1))) = _
  exact packed ..

private def address (s : State) (base : BitVec 5) : BitVec 64 :=
  s.readReg64 (.gpr base) + s.readReg64 (.gpr 1#5)

private def offset (base : BitVec 5) : AddrMode :=
  .RegOffset (.gpr base) (.gpr 1#5) .UXTX 0

private theorem loadLayer (s : State) :
    step s 0xfc6168c0 = execInstWithSvc id (.ldrSimd .D64 0 (offset 6#5)) s := rfl
private theorem loadMaster (s : State) :
    step s 0xfc616a61 = execInstWithSvc id (.ldrSimd .D64 1 (offset 19#5)) s := rfl
private theorem storeMaster (s : State) :
    step s 0xfc216a60 = execInstWithSvc id (.strSimd .D64 0 (offset 19#5)) s := rfl

def mergeWords : List (BitVec 32) :=
  [0x0f00e422, 0xfc6168c0, 0xfc616a61, 0x0e228400,
    0x0e228421, 0x2e216400, 0x2e228400, 0xfc216a60]

theorem bodyMemory (s : State)
    (rl : s.mem.canRead (address s 6#5) 8 = true)
    (rm : s.mem.canRead (address s 19#5) 8 = true)
    (wr : s.mem.canWrite (address s 19#5) 8 = true) :
    let t := mergeWords.foldl step s
    let layer := s.mem.readSimdSized .D64 (address s 6#5)
    let master := s.mem.readSimdSized .D64 (address s 19#5)
    t.mem = s.mem.writeSimdSized .D64 (address s 19#5) (scalarBytes master layer) := by
  simp [address, State.readReg64, State.readReg] at rl rm wr
  simp only [mergeWords, List.foldl_cons, List.foldl_nil, movi, loadLayer, loadMaster, addLayer, addMaster, umax, sub, storeMaster]
  simp (config := { ground := true }) only [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, offset, evalAddrMode, extendVal, SimdMemSize.bytes, State.writeVReg128,
    State.advancePC, State.setPC, State.readReg64, State.readReg, Nat.reducePow, BitVec.shiftLeft_zero,
    BitVec.setWidth_eq, rl, rm, wr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp (config := { ground := true }) [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, offset, evalAddrMode, extendVal, SimdMemSize.bytes, State.writeVReg128,
    State.readVReg128, VRegFile.read, VRegFile.write, State.advancePC, State.setPC, State.setMem,
    State.readReg64, State.readReg, address, rl, rm, wr]
  exact congrArg (s.mem.writeSimdSized .D64 (address s 19#5)) (packed ..)


open NoCompiler.ISA.AArch64.Rel

private def cellAddress (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 i

/-- The branch predicates and optional byte store of the scalar merge. -/
private def scalarCell (m : Memory) (layer master : BitVec 64) : Memory :=
  let layerByte := m.read8 layer
  let into := m.read8 master
  if layerByte != 255#8 && (into == 255#8 || into.ult layerByte) then m.write8 master layerByte else m

private def scalarPrefix (m : Memory) (layer master : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => scalarCell (scalarPrefix m layer master n) (cellAddress layer n) (cellAddress master n)

private theorem scalarCellView (m : Memory) (layer master p : BitVec 64) :
    (scalarCell m layer master).read8 p =
      if p = master then mergeByte (m.read8 master) (m.read8 layer) else m.read8 p := by
  by_cases addr : p = master
  · subst p
    simp only [scalarCell, mergeByte, ↓reduceIte]
    by_cases layerKnown : m.read8 layer = 255#8
    · simp [layerKnown]
    · cases take : ((m.read8 master == 255#8) || (m.read8 master).ult (m.read8 layer)) <;>
        simp [layerKnown, take, read8_write8']
  · simp only [addr, ↓reduceIte, scalarCell]
    split <;> simp [addr, read8_write8']

/-- Disjointness is needed only for an earlier scalar store and a later layer read. -/
private def independent (layer master : BitVec 64) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → cellAddress layer j ≠ cellAddress master i

private theorem scalarPrefixView (m : Memory) (layer master : BitVec 64) (n : Nat)
    (bound : n ≤ 8) (separate : independent layer master n) (p : BitVec 64) :
    let i := (p - master).toNat
    (scalarPrefix m layer master n).read8 p =
      if i < n then mergeByte (m.read8 p) (m.read8 (cellAddress layer i)) else m.read8 p := by
  induction n generalizing p with
  | zero => simp [scalarPrefix]
  | succ n ih =>
    have small : n < 2^64 := by omega
    have prior := ih (by omega) (fun i j lij hj => separate i j lij (by omega))
    have masterIndex : (cellAddress master n - master).toNat = n :=
      (eq_add_iff _ _ small).mp rfl
    have layerIndex : ¬ (cellAddress layer n - master).toNat < n := by
      intro h
      exact separate _ n h (by omega) ((eq_add_iff _ _ (by omega)).mpr rfl)
    have beforeMaster : (scalarPrefix m layer master n).read8 (cellAddress master n) =
        m.read8 (cellAddress master n) := by
      rw [prior, masterIndex]
      simp
    have beforeLayer : (scalarPrefix m layer master n).read8 (cellAddress layer n) =
        m.read8 (cellAddress layer n) := by rw [prior, if_neg layerIndex]
    simp only [scalarPrefix, scalarCellView, beforeMaster, beforeLayer]
    by_cases isLast : p = cellAddress master n
    · subst p
      simp [masterIndex]
    · have notLast : (p - master).toNat ≠ n :=
        fun h => isLast ((eq_add_iff _ _ small).mpr h)
      have before : (p - master).toNat < n + 1 ↔ (p - master).toNat < n := by omega
      rw [if_neg isLast, prior]
      simp only [before]

private theorem laneOfRead (m : Memory) (a : BitVec 64) (k : Nat) (hk : k < 8) :
    ((m.readSimdSized .D64 a).extractLsb' (8 * k) 8) = m.read8 (cellAddress a k) := by
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases casesK with h | h | h | h | h | h | h | h <;> subst k <;>
    simp (config := { ground := true }) [Memory.readSimdSized, Memory.read64, cellAddress] <;> bv_decide

private theorem packedLane (master layer : BitVec 128) (k : Nat) (hk : k < 8) :
    (scalarBytes master layer).extractLsb' (8 * k) 8 =
      mergeByte (master.extractLsb' (8 * k) 8) (layer.extractLsb' (8 * k) 8) := by
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases casesK with h | h | h | h | h | h | h | h <;> subst k <;>
    simp (config := { ground := true }) [scalarBytes, zipSimdLanes, mergeByte] <;> bv_decide

theorem scalarBlockView (m : Memory) (layer master p : BitVec 64)
    (safe : independent layer master 8) :
    let a := m.readSimdSized .D64 layer
    let b := m.readSimdSized .D64 master
    (scalarPrefix m layer master 8).read8 p = (m.writeSimdSized .D64 master (scalarBytes b a)).read8 p := by
  dsimp only
  let packedValue := scalarBytes (m.readSimdSized .D64 master) (m.readSimdSized .D64 layer)
  change _ = (m.writeSized .X64 master (packedValue.truncate 64)).read8 p
  rw [scalarPrefixView m layer master 8 (by decide) safe p]
  have written := congrFun (view_writeSized m .X64 master (packedValue.truncate 64)) p
  simp only [view, MemWidth.bytes] at written
  rw [written]
  rw [NoCompiler.Machine.Bytes.writeLE_apply _ _ _ (by decide)]
  let i := (p - master).toNat
  by_cases inside : i < 8
  · have sameAddress : p = cellAddress master i := (eq_add_iff _ _ (by omega)).mpr rfl
    rw [if_pos inside, if_pos inside]
    change mergeByte (m.read8 p) (m.read8 (cellAddress layer i)) =
      BitVec.ofNat 8 ((packedValue.truncate 64).toNat / 256 ^ i)
    rw [← byte_of _ _ (by omega)]
    have clip : (packedValue.truncate 64).extractLsb' (8 * i) 8 =
        packedValue.extractLsb' (8 * i) 8 := by
      have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases casesI with h | h | h | h | h | h | h | h <;> rw [h] <;> bv_decide
    rw [clip, packedLane _ _ _ inside, laneOfRead _ _ _ inside, laneOfRead _ _ _ inside]
    rw [← sameAddress]
  · rw [if_neg inside, if_neg inside]
    rfl


/-- The one-sided guard yields the read-after-write separation needed by the scalar block. -/
theorem independentOfGuard (layer master column width : BitVec 64)
    (lowLayer : layer.toNat < 2 ^ 48)
    (lowMaster : master.toNat < 2 ^ 48)
    (lowColumn : column.toNat < 2 ^ 32)
    (lowWidth : width.toNat < 2 ^ 32)
    (separate : (layer + width + 8).toNat ≤ master.toNat) :
    independent (layer + column) (master + column) 8 := by
  intro i j ij j8
  have i8 : i < 8 := by omega
  have ii : (BitVec.ofNat 64 i).toNat = i := by
    simp only [BitVec.toNat_ofNat]
    omega
  have jj : (BitVec.ofNat 64 j).toNat = j := by
    simp only [BitVec.toNat_ofNat]
    omega
  intro h
  have eq := congrArg BitVec.toNat h
  have lc : layer.toNat + column.toNat < 2^64 := by omega
  have mc : master.toNat + column.toNat < 2^64 := by omega
  have lcj : layer.toNat + column.toNat + j < 2^64 := by omega
  have mci : master.toNat + column.toNat + i < 2^64 := by omega
  have lw : layer.toNat + width.toNat < 2^64 := by omega
  have lw8 : layer.toNat + width.toNat + 8 < 2^64 := by omega
  have eight : (8 : BitVec 64).toNat = 8 := by decide
  simp only [cellAddress, BitVec.toNat_add, ii, jj, Nat.mod_eq_of_lt lc, Nat.mod_eq_of_lt mc,
    Nat.mod_eq_of_lt lcj, Nat.mod_eq_of_lt mci] at eq
  simp only [BitVec.toNat_add, eight, Nat.mod_eq_of_lt lw, Nat.mod_eq_of_lt lw8] at separate
  omega

/-- Read the pointer metadata after the block under the existing separation precondition. -/
theorem scalarPrefixPointer (m : Memory) (layer master slot : BitVec 64)
    (safe : independent layer master 8)
    (slotApart : ∀ i < 8, ∀ j < 8, cellAddress slot i ≠ cellAddress master j) :
    (scalarPrefix m layer master 8).read64 slot = m.read64 slot := by
  have same (i : Nat) (hi : i < 8) :
      (scalarPrefix m layer master 8).read8 (cellAddress slot i) = m.read8 (cellAddress slot i) := by
    rw [scalarPrefixView m layer master 8 (by decide) safe]
    have off : ¬ (cellAddress slot i - master).toNat < 8 := by
      intro h
      exact slotApart i hi _ h ((eq_add_iff _ _ (by omega)).mpr rfl)
    exact if_neg off ▸ rfl
  simp only [Memory.read64]
  simp only [cellAddress, BitVec.ofNat_eq_ofNat] at same
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem guardedBodyMatchesPrefix (s : State) (p : BitVec 64)
    (rdLayer : s.mem.canRead (address s 6#5) 8 = true)
    (rdMaster : s.mem.canRead (address s 19#5) 8 = true)
    (wrMaster : s.mem.canWrite (address s 19#5) 8 = true)
    (apart : independent (address s 6#5) (address s 19#5) 8) :
    let t := mergeWords.foldl step s
    t.mem.read8 p = (scalarPrefix s.mem (address s 6#5) (address s 19#5) 8).read8 p := by
  have h := bodyMemory s rdLayer rdMaster wrMaster
  dsimp only at h ⊢
  rw [h]
  exact (scalarBlockView s.mem (address s 6#5) (address s 19#5) p apart).symm

/-! Scalar sentinel branches from the original loop at 0xedb40 and 0xedb4c. -/

private def cmpByte (a b : BitVec 8) : PState :=
  (AddWithCarry32 (a.zeroExtend 32) (~~~(b.zeroExtend 32)) true).2

private theorem eqUnknown (a : BitVec 8) :
    (cmpByte a 255#8).z = (a == 255#8) := by
  simp only [cmpByte, AddWithCarry32]
  bv_decide

private theorem doesStore (layer master : BitVec 8) :
    !ConditionHolds .LS
      (if (cmpByte master 255#8).z then PState.ofBits4 2 else cmpByte layer master) =
      ((master == 255#8) || master.ult layer) := by
  simp only [cmpByte, ConditionHolds, PState.ofBits4, AddWithCarry32]
  bv_decide

theorem layerCompare (s : State) (l : BitVec 8)
    (hl : s.readReg32 (.gpr 6#5) = l.zeroExtend 32) :
    (step s 0x7103fcdf).pstate.z = (l == 255#8) := by
  change (execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 6#5) 255 false) s).pstate.z = _
  simp (config := { ground := true }) [execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, hl,
    State.advancePC, State.setPState, State.writeReg, State.writeReg64]
  change (cmpByte l 255#8).z = _
  exact eqUnknown l

theorem masterCompare (s : State) (l m : BitVec 8)
    (hl : s.readReg32 (.gpr 6#5) = l.zeroExtend 32)
    (hm : s.readReg32 (.gpr 7#5) = m.zeroExtend 32) :
    !ConditionHolds .LS (step (step s 0x7103fcff) 0x7a4710c2).pstate =
      ((m == 255#8) || m.ult l) := by
  change !ConditionHolds .LS (execInstWithSvc id
    (.condCompareReg .W32 true (.gpr 6#5) (.gpr 7#5) 2 .NE)
      (execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 255 false) s)).pstate = _
  simp [State.readReg32, State.readReg64, RegFile.read] at hl hm
  simp (config := { ground := true }) [execInstWithSvc, execAddSubImm, execCondCompare,
    evalAddSub, State.readReg, State.readReg32, State.readReg64, RegFile.read, hl, hm,
    State.advancePC, State.setPState, State.writeReg, State.writeReg64, ConditionHolds]
  have h := doesStore l m
  cases hz : (cmpByte m 255#8).z <;>
    simp [cmpByte] at hz <;>
    first
    | simpa [cmpByte, ConditionHolds, hz, PState.ofBits4] using h
    | simp [cmpByte, ConditionHolds, hz, PState.ofBits4] at h ⊢
      intro notUnknown
      exact h.resolve_left notUnknown

/-! Original scalar instructions and their memory effect over consecutive cells. -/

private def tableSlot (s : State) := s.readReg64 (.gpr 20#5) + 272
private def column (s : State) : BitVec 64 := (s.readReg64 (.gpr 1#5)).truncate 32 |>.zeroExtend 64
private def layerCell (s : State) := s.mem.read64 (tableSlot s) + column s
private def masterCell (s : State) := s.readReg64 (.gpr 19#5) + column s

private def scalarIteration (s : State) : State :=
  let beforeLayerBranch :=
    ([0xf9408a86, 0x2a0103e8, 0x386148c6, 0x11000421, 0x7103fcdf] : List (BitVec 32)).foldl step s
  let layerBranch := step beforeLayerBranch 0x540000c0
  let merged :=
    if beforeLayerBranch.pstate.z then layerBranch else
      let beforeStoreBranch :=
        ([0x38686a67, 0x7103fcff, 0x7a4710c2] : List (BitVec 32)).foldl step layerBranch
      let storeBranch := step beforeStoreBranch 0x54000049
      if ConditionHolds .LS beforeStoreBranch.pstate then storeBranch else step storeBranch 0x38286a66
  step (step merged 0x6b01013f) 0x54fffe81

private theorem skipKnown (layer master : BitVec 8) :
    (!(cmpByte layer master).c || (cmpByte layer master).z) = !(master.ult layer) := by
  simp only [cmpByte, AddWithCarry32]
  bv_decide

private theorem skipProp (layer master : BitVec 8) :
    ((cmpByte layer master).c = false ∨ (cmpByte layer master).z = true) ↔
      master.ult layer = false := by
  have eq := skipKnown layer master
  cases c : (cmpByte layer master).c <;>
    cases z : (cmpByte layer master).z <;>
    cases ult : master.ult layer <;> simp_all

set_option maxHeartbeats 850000 in
private theorem collapseScalarIterationMemory (s : State)
    (tableReadable : s.mem.canRead (tableSlot s) 8 = true)
    (layerReadable : s.mem.canRead (layerCell s) 1 = true)
    (masterReadable : s.mem.canRead (masterCell s) 1 = true)
    (masterWritable : s.mem.canWrite (masterCell s) 1 = true) :
    (scalarIteration s).mem = scalarCell s.mem (layerCell s) (masterCell s) := by
  have tableLoad (u : State) : step u 0xf9408a86 =
      execInstWithSvc id (.ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 20#5) 272)) u := rfl
  have copyCol (u : State) : step u 0x2a0103e8 =
      execInstWithSvc id (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 1#5) .LSL 0) u := rfl
  have layerLoad (u : State) : step u 0x386148c6 =
      execInstWithSvc id (.ldr .W32 .B8 false (.gpr 6#5) (.RegOffset (.gpr 6#5) (.gpr 1#5) .UXTW 0)) u := rfl
  have increment (u : State) : step u 0x11000421 =
      execInstWithSvc id (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1 false) u := rfl
  have cmpLayer (u : State) : step u 0x7103fcdf =
      execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 6#5) 255 false) u := rfl
  have branchLayer (u : State) : step u 0x540000c0 =
      execInstWithSvc id (.bCond .EQ 24) u := rfl
  have masterLoad (u : State) : step u 0x38686a67 =
      execInstWithSvc id (.ldr .W32 .B8 false (.gpr 7#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u := rfl
  have cmpMaster (u : State) : step u 0x7103fcff =
      execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 255 false) u := rfl
  have compare (u : State) : step u 0x7a4710c2 =
      execInstWithSvc id (.condCompareReg .W32 true (.gpr 6#5) (.gpr 7#5) 2 .NE) u := rfl
  have branchStore (u : State) : step u 0x54000049 =
      execInstWithSvc id (.bCond .LS 8) u := rfl
  have masterStore (u : State) : step u 0x38286a66 =
      execInstWithSvc id (.str .B8 (.gpr 6#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u := rfl
  have tail (u : State) : (step (step u 0x6b01013f) 0x54fffe81).mem = u.mem := by
    change (execInstWithSvc id (.bCond .NE (-48))
      (execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) u)).mem = _
    simp [execInstWithSvc, evalAddSub, State.advancePC, State.setPC,
      State.setPState, State.writeReg, State.writeReg64]
    split <;> rfl
  unfold scalarIteration
  rw [tail]
  simp [tableSlot, layerCell, masterCell, column, State.readReg64, State.readReg, RegFile.read] at tableReadable layerReadable masterReadable masterWritable
  simp only [List.foldl_cons, List.foldl_nil, tableLoad, copyCol, layerLoad, increment, cmpLayer,
    branchLayer, masterLoad, cmpMaster, compare, branchStore, masterStore]
  simp (config := { ground := true }) [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Memory.readSized,
    State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    State.setPState, State.advancePC, State.setPC, State.setMem, evalAddSub, evalLogical, shiftVal, shift32,
    ConditionHolds, Memory.writeSized, scalarCell, layerCell, masterCell, tableSlot, column,
    tableReadable, layerReadable, masterReadable, masterWritable]
  let source := s.mem.read8 (s.mem.read64 (s.regs.regs 20#5 + 272#64) +
      ((s.regs.regs 1#5).truncate 32).zeroExtend 64)
  have sourceKnown := eqUnknown source
  change (AddWithCarry32 (source.zeroExtend 32) 4294967040#32 true).snd.z = _ at sourceKnown
  dsimp only [source] at sourceKnown
  simp only [sourceKnown]
  by_cases unknown : source = 255#8
  · dsimp only [source] at unknown
    simp [unknown, shiftVal, shift32, masterReadable, masterWritable]
  · dsimp only [source] at unknown
    simp [unknown, shiftVal, shift32, masterReadable, masterWritable]
    let destination := s.mem.read8 (s.regs.regs 19#5 + ((s.regs.regs 1#5).truncate 32).zeroExtend 64)
    have destKnown := eqUnknown destination
    change (AddWithCarry32 (destination.zeroExtend 32) 4294967040#32 true).snd.z = _ at destKnown
    dsimp only [destination] at destKnown
    simp only [destKnown]
    have skips := skipProp source destination
    simp [source, destination, cmpByte] at skips
    by_cases destUnknown : destination = 255#8
    · dsimp only [destination] at destUnknown
      simp [destUnknown, State.readReg32, RegFile.read, shiftVal, shift32,
        masterReadable, masterWritable, unknown]
    · dsimp only [destination] at destUnknown
      simp [destUnknown, State.readReg32, RegFile.read, shiftVal, shift32,
        masterReadable, masterWritable, unknown]
      simp only [skips]
      by_cases lt : destination.ult source = true <;> simp [source, destination] at lt <;> simp [lt, masterWritable, State.setMem, State.advancePC, State.setPC]


private def scalarMachinePrefix (s : State) : Nat → State
  | 0 => s
  | n + 1 => scalarIteration (scalarMachinePrefix s n)

private def scalarAddressesAndPermissions (s : State) (layer master : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n,
    let t := scalarMachinePrefix s i
    layerCell t = cellAddress layer i ∧ masterCell t = cellAddress master i ∧
    t.mem.canRead (tableSlot t) 8 = true ∧ t.mem.canRead (layerCell t) 1 = true ∧
    t.mem.canRead (masterCell t) 1 = true ∧ t.mem.canWrite (masterCell t) 1 = true

theorem scalarMachineMemory (s : State) (layer master : BitVec 64) (n : Nat)
    (facts : scalarAddressesAndPermissions s layer master n) :
    (scalarMachinePrefix s n).mem = scalarPrefix s.mem layer master n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨al, am, table, rl, rm, wr⟩ := facts n (by omega)
    have prev := ih (fun i hi => facts i (by omega))
    simp only [scalarMachinePrefix, scalarPrefix]
    rw [collapseScalarIterationMemory _ table rl rm wr, al, am, prev]

theorem guardedBodyMatchesScalarRun (s r : State) (p : BitVec 64)
    (sameMemory : s.mem = r.mem)
    (rdLayer : r.mem.canRead (address r 6#5) 8 = true)
    (rdMaster : r.mem.canRead (address r 19#5) 8 = true)
    (wrMaster : r.mem.canWrite (address r 19#5) 8 = true)
    (apart : independent (address r 6#5) (address r 19#5) 8)
    (facts : scalarAddressesAndPermissions s (address r 6#5) (address r 19#5) 8) :
    (mergeWords.foldl step r).mem.read8 p = (scalarMachinePrefix s 8).mem.read8 p := by
  rw [guardedBodyMatchesPrefix r p rdLayer rdMaster wrMaster apart, scalarMachineMemory s _ _ 8 facts,
    sameMemory]

end Nav2.MergeEight
