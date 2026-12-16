import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Step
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

private def scalarLive (s : State) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (s.readReg64 (.gpr 1#5), s.readReg64 (.gpr 9#5),
    s.readReg64 (.gpr 19#5), s.readReg64 (.gpr 20#5))

private theorem branchLive (s : State) (cond : CondCode) (off : BitVec 64) :
    scalarLive (execInstWithSvc id (.bCond cond off) s) = scalarLive s := by
  simp only [execInstWithSvc]
  split <;> rfl

private theorem storeLive (s : State) :
    scalarLive (step s 0x38286a66) = scalarLive s := by
  change scalarLive (execInstWithSvc id
    (.str .B8 (.gpr 6#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) s) = _
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    scalarLive, State.setStatus, State.setMem, State.advancePC, State.setPC]
  split <;> simp [State.readReg64, State.readReg]

private theorem compareLive (s : State) :
    scalarLive (step s 0x7a4710c2) = scalarLive s := by
  change scalarLive (execInstWithSvc id
    (.condCompareReg .W32 true (.gpr 6#5) (.gpr 7#5) 2 .NE) s) = _
  simp [execInstWithSvc, evalAddSub, scalarLive, State.setPState, State.setPC, State.advancePC]
  split <;> simp [State.readReg64, State.readReg]

private theorem loadLive (s : State) (w : RegWidth) (sz : MemWidth) (addr : AddrMode) (r : BitVec 5)
    (r1 : r ≠ 1#5) (r9 : r ≠ 9#5) (r19 : r ≠ 19#5) (r20 : r ≠ 20#5)
    (noWriteback : (evalAddrMode s addr).2 = none) :
    scalarLive (execInstWithSvc id (.ldr w sz false (.gpr r) addr) s) = scalarLive s := by
  simp only [execInstWithSvc, execLdr]
  split
  · rfl
  · split
    · rfl
    · rw [noWriteback]
      by_cases zr : r = 31#5 <;> cases w <;>
        simp [zr, scalarLive, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
          State.advancePC, State.setPC, RegFile.read, RegFile.write, r1, r9, r19, r20,
          Ne.symm r1, Ne.symm r9, Ne.symm r19, Ne.symm r20]

private theorem scalarLiveWriteCol (s : State) :
    scalarLive (step s 0x11000421) =
      ((column s + 1).truncate 32 |>.zeroExtend 64,
        s.readReg64 (.gpr 9#5), s.readReg64 (.gpr 19#5), s.readReg64 (.gpr 20#5)) := by
  change scalarLive (execInstWithSvc id (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1 false) s) = _
  simp [execInstWithSvc, scalarLive, evalAddSub, AddWithCarry32, State.readReg64, State.readReg32,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, RegFile.read,
    RegFile.write, column]
  bv_decide

private def bump (r : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=
  ((r.1 + 1).truncate 32 |>.zeroExtend 64, r.2)

private theorem scalarLiveBump (s : State) :
    scalarLive (step s 0x11000421) = bump (scalarLive s) := by
  rw [scalarLiveWriteCol]
  simp [bump, scalarLive, column]
  bv_decide

private theorem scalarIterationFrame (s : State) :
    scalarLive (scalarIteration s) = bump (scalarLive s) := by
  have prep1 (u : State) : scalarLive (step u 0xf9408a86) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 20#5) 272)) u) = _
    exact loadLive _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
  have prep2 (u : State) : scalarLive (step u 0x2a0103e8) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 1#5) .LSL 0) u) = _
    simp [execInstWithSvc, scalarLive, State.readReg64, State.readReg, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC,
      State.setPState, evalLogical]
  have prep3 (u : State) : scalarLive (step u 0x386148c6) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.ldr .W32 .B8 false (.gpr 6#5)
      (.RegOffset (.gpr 6#5) (.gpr 1#5) .UXTW 0)) u) = _
    exact loadLive _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
  have cmpL (u : State) : scalarLive (step u 0x7103fcdf) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 6#5) 255 false) u) = _
    simp [execInstWithSvc, scalarLive, evalAddSub, State.writeReg, State.writeReg64,
      State.advancePC, State.setPState, State.setPC, State.readReg64, State.readReg]
  have branchL (u : State) : scalarLive (step u 0x540000c0) = scalarLive u := branchLive u .EQ 24
  have getMaster (u : State) : scalarLive (step u 0x38686a67) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.ldr .W32 .B8 false (.gpr 7#5)
      (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u) = _
    exact loadLive _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
  have cmpM (u : State) : scalarLive (step u 0x7103fcff) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 255 false) u) = _
    simp [execInstWithSvc, scalarLive, evalAddSub, State.writeReg, State.writeReg64,
      State.advancePC, State.setPState, State.setPC, State.readReg64, State.readReg]
  have branchS (u : State) : scalarLive (step u 0x54000049) = scalarLive u := branchLive u .LS 8
  have cmpEnd (u : State) : scalarLive (step u 0x6b01013f) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) u) = _
    simp [execInstWithSvc, scalarLive, evalAddSub, State.writeReg, State.writeReg64,
      State.advancePC, State.setPState, State.setPC, State.readReg64, State.readReg]
  have branchEnd (u : State) : scalarLive (step u 0x54fffe81) = scalarLive u := branchLive u .NE (-48)
  let u := step (step (step (step (step s 0xf9408a86) 0x2a0103e8) 0x386148c6) 0x11000421) 0x7103fcdf
  let b := step u 0x540000c0
  let t := step (step (step b 0x38686a67) 0x7103fcff) 0x7a4710c2
  unfold scalarIteration
  simp only [branchEnd, cmpEnd, List.foldl_cons, List.foldl_nil]
  by_cases z : u.pstate.z = true
  · dsimp only [u] at z
    simp only [z, ↓reduceIte, branchL, cmpL, scalarLiveBump, prep3, prep2, prep1]
  · by_cases take : ConditionHolds .LS t.pstate = true <;>
      dsimp only [t, b, u] at z take <;>
      simp only [z, take, Bool.false_eq_true, ↓reduceIte, storeLive, branchS, compareLive, cmpM, getMaster,
        branchL, cmpL, scalarLiveBump, prep3, prep2, prep1]


open NoCompiler.ISA.AArch64.Typed

private theorem scalarCellMono (m : Memory) (layer master : BitVec 64) :
    MemMono m (scalarCell m layer master) := by
  by_cases write : ((m.read8 layer != 255#8) &&
      (m.read8 master == 255#8 || (m.read8 master).ult (m.read8 layer))) = true
  · simpa only [scalarCell, write, Bool.false_eq_true, ↓reduceIte] using memMono_write8 m master (m.read8 layer)
  · simpa only [scalarCell, write, Bool.false_eq_true, ↓reduceIte] using MemMono.refl m

private theorem scalarPrefixMono (m : Memory) (layer master : BitVec 64) (n : Nat) :
    MemMono m (scalarPrefix m layer master n) := by
  induction n with
  | zero => exact MemMono.refl _
  | succ n ih => exact ih.trans (scalarCellMono _ _ _)

private theorem canReadByte (m : Memory) (a : BitVec 64) (n i : Nat) (hi : i < n)
    (hr : m.canRead a n = true) : m.canRead (cellAddress a i) 1 = true := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
      Bool.and_eq_true] at hr
    cases i with
    | zero =>
      simp only [cellAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true]
      exact ⟨hr.1.1, hr.2.1⟩
    | succ i =>
      have next : m.canRead (a + 1#64) n = true :=
        by simp only [Memory.canRead, Bool.and_eq_true]; exact ⟨hr.1.2, hr.2.2⟩
      have same : cellAddress a (i + 1) = cellAddress (a + 1#64) i := by
        apply BitVec.eq_of_toNat_eq
        simp [cellAddress, BitVec.toNat_add]
        omega
      rw [same]
      exact ih _ _ (by omega) next

private theorem canWriteByte (m : Memory) (a : BitVec 64) (n i : Nat) (hi : i < n)
    (hw : m.canWrite a n = true) : m.canWrite (cellAddress a i) 1 = true := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    simp only [Memory.canWrite, Memory.allPerm, Bool.and_eq_true] at hw
    cases i with
    | zero =>
      simpa [cellAddress, Memory.canWrite, Memory.allPerm] using hw.1
    | succ i =>
      have same : cellAddress a (i + 1) = cellAddress (a + 1#64) i := by
        apply BitVec.eq_of_toNat_eq
        simp [cellAddress, BitVec.toNat_add]
        omega
      rw [same]
      exact ih _ _ (by omega) hw.2

private theorem readSpanMono {m m' : Memory} (mono : MemMono m m') (a : BitVec 64) (n : Nat)
    (hr : m.canRead a n = true) : m'.canRead a n = true :=
  canRead_of_bytes m' n a (fun i hi => mono.canRead1 (canReadByte m a n i hi hr))

private theorem scalarPrefixPointerN (m : Memory) (layer master slot : BitVec 64) (n total : Nat)
    (bound : n ≤ total)
    (slotApart : ∀ i < 8, ∀ j < total, cellAddress slot i ≠ cellAddress master j) :
    (scalarPrefix m layer master n).read64 slot = m.read64 slot := by
  have same (i : Nat) (hi : i < 8) :
      (scalarPrefix m layer master n).read8 (cellAddress slot i) = m.read8 (cellAddress slot i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [scalarPrefix, scalarCellView, if_neg (slotApart i hi n (by omega))]
      exact ih (by omega)
  simp only [Memory.read64]
  simp only [cellAddress, BitVec.ofNat_eq_ofNat] at same
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

private def entryFrame (s : State) (n : Nat) :=
  (column s + BitVec.ofNat 64 n, s.readReg64 (.gpr 9#5),
    s.readReg64 (.gpr 19#5), s.readReg64 (.gpr 20#5))

private theorem columnFits (s : State) (n : Nat)
    (width : (column s).toNat + n < 2^32) :
    ((column s + BitVec.ofNat 64 n).truncate 32).zeroExtend 64 =
      column s + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

set_option maxHeartbeats 1200000 in
private theorem cursorSpanFacts (s : State) (n total : Nat) (bound : n ≤ total)
    (initialCol : s.readReg64 (.gpr 1#5) = column s)
    (width : (column s).toNat + total < 2^32)
    (slotApart : ∀ i < 8, ∀ j < total, cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : s.mem.canRead (layerCell s) total = true)
    (masterRead : s.mem.canRead (masterCell s) total = true)
    (masterWrite : s.mem.canWrite (masterCell s) total = true) :
    scalarLive (scalarMachinePrefix s n) = entryFrame s n ∧
      (scalarMachinePrefix s n).mem = scalarPrefix s.mem (layerCell s) (masterCell s) n ∧
      scalarAddressesAndPermissions s (layerCell s) (masterCell s) n := by
  induction n with
  | zero =>
    refine ⟨?_, rfl, ?_⟩
    · simp [scalarMachinePrefix, scalarLive, entryFrame, initialCol]
    · intro i hi
      omega
  | succ n ih =>
    obtain ⟨liveEq, memEq, smaller⟩ := ih (by omega)
    let t := scalarMachinePrefix s n
    have colEq : column t = column s + BitVec.ofNat 64 n := by
      have h := congrArg Prod.fst liveEq
      change t.readReg64 (.gpr 1#5) = column s + BitVec.ofNat 64 n at h
      have fits := columnFits s n (by omega : (column s).toNat + n < 2^32)
      unfold column at h ⊢
      rw [h]
      exact fits
    have masterBase := congrArg (fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => v.2.2.1) liveEq
    change t.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) at masterBase
    have slotBase := congrArg (fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => v.2.2.2) liveEq
    change t.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) at slotBase
    have slotEq : tableSlot t = tableSlot s := by simp only [tableSlot, slotBase]
    have pointer : t.mem.read64 (tableSlot t) = s.mem.read64 (tableSlot s) := by
      rw [slotEq]
      change (scalarMachinePrefix s n).mem.read64 _ = _
      rw [memEq]
      exact scalarPrefixPointerN _ _ _ _ n total (by omega) slotApart
    have layerAddr : layerCell t = cellAddress (layerCell s) n := by
      simp only [layerCell, cellAddress, pointer, colEq, BitVec.add_assoc]
    have masterAddr : masterCell t = cellAddress (masterCell s) n := by
      simp only [masterCell, cellAddress, masterBase, colEq, BitVec.add_assoc]
    have mono : MemMono s.mem t.mem := by
      change MemMono s.mem (scalarMachinePrefix s n).mem
      rw [memEq]
      exact scalarPrefixMono _ _ _ _
    have readSlot := readSpanMono mono _ _ slotRead
    rw [← slotEq] at readSlot
    have rdL := mono.canRead1 (canReadByte _ _ _ _ (by omega : n < total) layerRead)
    rw [← layerAddr] at rdL
    have rdM := mono.canRead1 (canReadByte _ _ _ _ (by omega : n < total) masterRead)
    rw [← masterAddr] at rdM
    have wrM := mono.canWrite1 (canWriteByte _ _ _ _ (by omega : n < total) masterWrite)
    rw [← masterAddr] at wrM
    refine ⟨?_, ?_, ?_⟩
    · change scalarLive (scalarIteration t) = entryFrame s (n + 1)
      rw [scalarIterationFrame, show scalarLive t = entryFrame s n from liveEq]
      simp only [bump, entryFrame, BitVec.ofNat_add]
      rw [← BitVec.add_assoc]
      have fits := columnFits s (n + 1) (by omega)
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at fits
      exact congrArg (fun x => (x, s.readReg64 (.gpr 9#5), s.readReg64 (.gpr 19#5),
        s.readReg64 (.gpr 20#5))) fits
    · change (scalarIteration t).mem = scalarPrefix s.mem (layerCell s) (masterCell s) (n + 1)
      rw [collapseScalarIterationMemory t readSlot rdL rdM wrM, layerAddr, masterAddr]
      exact congrArg (fun m => scalarCell m (cellAddress (layerCell s) n) (cellAddress (masterCell s) n)) memEq
    · intro i hi
      by_cases eq : i = n
      · subst i
        exact ⟨layerAddr, masterAddr, readSlot, rdL, rdM, wrM⟩
      · exact smaller i (by omega)


private def vectorTail (s : State) : State :=
  ([0x91002021, 0x9100056b, 0xeb0c017f, 0x54fffea3] : List (BitVec 32)).foldl step s

private theorem add64 (x y : BitVec 64) :
    (AddWithCarry64 x y false).fst = x + y := by
  simp only [AddWithCarry64]
  bv_decide

private theorem advanceColumn (s : State) :
    step s 0x91002021 = (s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 1#5) + 8)).advancePC := by
  change execInstWithSvc id (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 8 false) s = _
  simp [execInstWithSvc, evalAddSub, add64, State.readReg, State.writeReg]

private theorem advanceVisit (s : State) :
    step s 0x9100056b = (s.writeReg64 (.gpr 11#5) (s.readReg64 (.gpr 11#5) + 1)).advancePC := by
  change execInstWithSvc id (.addSubImm .W64 .ADD (.gpr 11#5) (.gpr 11#5) 1 false) s = _
  simp [execInstWithSvc, evalAddSub, add64, State.readReg, State.writeReg]

private theorem cmpVisit (s : State) :
    step s 0xeb0c017f = execInstWithSvc id
      (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0) s := rfl

private theorem branchVisit (s : State) :
    step s 0x54fffea3 = execInstWithSvc id (.bCond .CC (-44)) s := rfl

private theorem unsignedCarry (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).snd.c = !(a.ult b) := by
  simp only [AddWithCarry64]
  bv_decide

theorem tailEffect (s : State) :
    let t := vectorTail s
    let visit := s.readReg64 (.gpr 11#5) + 1
    t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) + 8 ∧
    t.readReg64 (.gpr 11#5) = visit ∧ t.mem = s.mem ∧
    t.pc = if visit.ult (s.readReg64 (.gpr 12#5)) then s.pc - 32 else s.pc + 16 := by
  simp only [vectorTail, List.foldl_cons, List.foldl_nil, advanceColumn, advanceVisit, cmpVisit, branchVisit]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg64, State.readReg, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    State.advancePC, State.setPC, State.setPState, ConditionHolds, unsignedCarry, BitVec.add_assoc]
  split <;> simp_all <;> bv_omega


private theorem writeSameOfReadable (m : Memory) (a : BitVec 64) (h : m.canRead a 1 = true) :
    m.write8 a (m.read8 a) = m := by
  apply Memory.ext
  funext p
  by_cases same : p = a
  · subst p
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true] at h
    obtain ⟨canRead, clean⟩ := h
    cases cell : m.cells a with
    | none => simp [Memory.perm, cell] at canRead
    | some x =>
      obtain ⟨q, value⟩ := x
      cases q with
      | none => simp [Memory.perm, cell] at canRead
      | some perm =>
        have noLazy : perm.lazyFree = false := by
          simpa [Memory.isLazyFree, cell] using clean
        cases perm
        simp only at noLazy
        simp [Memory.write8, Memory.rawPerm, Memory.read8, cell, noLazy]
  · simp [Memory.write8, same]

private theorem scalarCellWrite (m : Memory) (layer master : BitVec 64)
    (readable : m.canRead master 1 = true) :
    scalarCell m layer master = m.write8 master (mergeByte (m.read8 master) (m.read8 layer)) := by
  by_cases unknown : m.read8 layer = 255#8
  · simp [scalarCell, mergeByte, unknown, writeSameOfReadable m master readable]
  · cases take : ((m.read8 master == 255#8) || (m.read8 master).ult (m.read8 layer)) <;>
      simp [scalarCell, mergeByte, unknown, take, writeSameOfReadable m master readable]

private def snapshotPrefix (m : Memory) (layer master : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (snapshotPrefix m layer master n).write8 (cellAddress master n)
      (mergeByte (m.read8 (cellAddress master n)) (m.read8 (cellAddress layer n)))

private theorem scalarSnapshot (m : Memory) (layer master : BitVec 64) (n : Nat)
    (bound : n ≤ 8) (sep : independent layer master 8)
    (readable : m.canRead master 8 = true) :
    scalarPrefix m layer master n = snapshotPrefix m layer master n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have mono := scalarPrefixMono m layer master n
    have rd := mono.canRead1 (canReadByte m master 8 n (by omega) readable)
    simp only [scalarPrefix, snapshotPrefix]
    rw [scalarCellWrite _ _ _ rd]
    have prior := scalarPrefixView m layer master n (by omega) (fun i j ij jn => sep i j ij (by omega))
    have small : n < 2^64 := by omega
    have masterIndex : (cellAddress master n - master).toNat = n :=
      (eq_add_iff _ _ small).mp rfl
    have layerIndex : ¬ (cellAddress layer n - master).toNat < n := by
      intro h
      exact sep _ n h (by omega) ((eq_add_iff _ _ (by omega)).mpr rfl)
    have masterEq : (scalarPrefix m layer master n).read8 (cellAddress master n) =
        m.read8 (cellAddress master n) := by
      rw [prior, masterIndex]
      simp
    have layerEq : (scalarPrefix m layer master n).read8 (cellAddress layer n) =
        m.read8 (cellAddress layer n) := by
      rw [prior]
      exact if_neg layerIndex ▸ rfl
    rw [masterEq, layerEq, ih (by omega)]

private theorem vectorSnapshot (m : Memory) (layer master : BitVec 64) :
    m.writeSimdSized .D64 master
      (scalarBytes (m.readSimdSized .D64 master) (m.readSimdSized .D64 layer)) =
    snapshotPrefix m layer master 8 := by
  let word := scalarBytes (m.readSimdSized .D64 master) (m.readSimdSized .D64 layer)
  have byte (i : Nat) (hi : i < 8) :
      (word.truncate 64).extractLsb' (8 * i) 8 =
      mergeByte (m.read8 (cellAddress master i)) (m.read8 (cellAddress layer i)) := by
    have eq : (word.truncate 64).extractLsb' (8 * i) 8 = word.extractLsb' (8 * i) 8 := by
      have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases casesI with h | h | h | h | h | h | h | h <;> rw [h] <;> bv_decide
    rw [eq]
    change (scalarBytes _ _).extractLsb' (8 * i) 8 = _
    rw [packedLane _ _ _ hi, laneOfRead _ _ _ hi, laneOfRead _ _ _ hi]
  change m.writeSimdSized .D64 master word = _
  simp only [Memory.writeSimdSized, Memory.write64, snapshotPrefix]
  simp only [cellAddress] at byte ⊢
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
    byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

theorem guardedBodyMatchesPrefixMemory (r : State)
    (rdLayer : r.mem.canRead (address r 6#5) 8 = true)
    (rdMaster : r.mem.canRead (address r 19#5) 8 = true)
    (wrMaster : r.mem.canWrite (address r 19#5) 8 = true)
    (apart : independent (address r 6#5) (address r 19#5) 8) :
    (mergeWords.foldl step r).mem = scalarPrefix r.mem (address r 6#5) (address r 19#5) 8 := by
  have h := bodyMemory r rdLayer rdMaster wrMaster
  dsimp only at h
  rw [h, vectorSnapshot, scalarSnapshot _ _ _ _ (by decide) apart rdMaster]


/-! At a guarded vector visit, the original cell addresses and permissions follow
    from the common column, stable pointer slot, and validated memory spans. -/
set_option maxHeartbeats 1000000 in
theorem guardedVisitFullMemory (s r : State) (width : BitVec 64)
    (memory : s.mem = r.mem)
    (columnEq : r.readReg64 (.gpr 1#5) = column s)
    (columnZext : s.readReg64 (.gpr 1#5) = column s)
    (layerEq : r.readReg64 (.gpr 6#5) = s.mem.read64 (tableSlot s))
    (masterEq : r.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5))
    (columnBound : (column s).toNat + 8 < 2^32)
    (layerBound : (r.readReg64 (.gpr 6#5)).toNat < 2^48)
    (masterBound : (r.readReg64 (.gpr 19#5)).toNat < 2^48)
    (widthBound : width.toNat < 2^32)
    (guard : (r.readReg64 (.gpr 6#5) + width + 8).toNat ≤
      (r.readReg64 (.gpr 19#5)).toNat)
    (slotApart : ∀ i < 8, ∀ j < 8, cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : r.mem.canRead (address r 6#5) 8 = true)
    (masterRead : r.mem.canRead (address r 19#5) 8 = true)
    (masterWrite : r.mem.canWrite (address r 19#5) 8 = true) :
    (mergeWords.foldl step r).mem = (scalarMachinePrefix s 8).mem := by
  have source : address r 6#5 = layerCell s := by
    simp only [address, layerCell, layerEq, columnEq]
  have target : address r 19#5 = masterCell s := by
    simp only [address, masterCell, masterEq, columnEq]
  have apart := independentOfGuard _ _ (column s) width layerBound masterBound
    (by omega) widthBound guard
  change independent (r.readReg64 (.gpr 6#5) + column s)
    (r.readReg64 (.gpr 19#5) + column s) 8 at apart
  rw [← columnEq] at apart
  change independent (address r 6#5) (address r 19#5) 8 at apart
  have srcRead := layerRead
  rw [← memory, source] at srcRead
  have dstRead := masterRead
  rw [← memory, target] at dstRead
  have dstWrite := masterWrite
  rw [← memory, target] at dstWrite
  have facts := (cursorSpanFacts s 8 8 (by decide) columnZext columnBound slotApart
    slotRead srcRead dstRead dstWrite).2.2
  rw [← source, ← target] at facts
  rw [guardedBodyMatchesPrefixMemory r layerRead masterRead masterWrite apart,
    scalarMachineMemory s _ _ 8 facts, memory]



/-! At a guarded vector visit, the original cell addresses and permissions follow
    from the common column, stable pointer slot, and validated memory spans. -/
set_option maxHeartbeats 1000000 in
theorem guardedVisitMemory (s r : State) (p width : BitVec 64)
    (memory : s.mem = r.mem)
    (columnEq : r.readReg64 (.gpr 1#5) = column s)
    (columnZext : s.readReg64 (.gpr 1#5) = column s)
    (layerEq : r.readReg64 (.gpr 6#5) = s.mem.read64 (tableSlot s))
    (masterEq : r.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5))
    (columnBound : (column s).toNat + 8 < 2^32)
    (layerBound : (r.readReg64 (.gpr 6#5)).toNat < 2^48)
    (masterBound : (r.readReg64 (.gpr 19#5)).toNat < 2^48)
    (widthBound : width.toNat < 2^32)
    (guard : (r.readReg64 (.gpr 6#5) + width + 8).toNat ≤
      (r.readReg64 (.gpr 19#5)).toNat)
    (slotApart : ∀ i < 8, ∀ j < 8, cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : r.mem.canRead (address r 6#5) 8 = true)
    (masterRead : r.mem.canRead (address r 19#5) 8 = true)
    (masterWrite : r.mem.canWrite (address r 19#5) 8 = true) :
    (mergeWords.foldl step r).mem.read8 p = (scalarMachinePrefix s 8).mem.read8 p := by
  exact congrArg (fun m : Memory => m.read8 p)
    (guardedVisitFullMemory s r width memory columnEq columnZext layerEq masterEq columnBound
      layerBound masterBound widthBound guard slotApart slotRead layerRead masterRead masterWrite)

set_option maxHeartbeats 850000 in
theorem scalarIterationPC (s : State)
    (tableReadable : s.mem.canRead (tableSlot s) 8 = true)
    (layerReadable : s.mem.canRead (layerCell s) 1 = true)
    (masterReadable : s.mem.canRead (masterCell s) 1 = true)
    (masterWritable : s.mem.canWrite (masterCell s) 1 = true) :
    (scalarIteration s).pc =
      if s.readReg32 (.gpr 9#5) = s.readReg32 (.gpr 1#5) + 1 then s.pc + 52 else s.pc := by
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
  have tail (u : State) : (step (step u 0x6b01013f) 0x54fffe81).pc =
      if u.readReg32 (.gpr 9#5) = u.readReg32 (.gpr 1#5) then u.pc + 8 else u.pc - 44 := by
    change (execInstWithSvc id (.bCond .NE (-48))
      (execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) u)).pc = _
    have eqFlag (a b : BitVec 32) : (AddWithCarry32 a (~~~b) true).snd.z = (a == b) := by
      simp only [AddWithCarry32]
      bv_decide
    simp [execInstWithSvc, evalAddSub, State.advancePC, State.setPC, State.setPState, State.writeReg,
      State.readReg, State.writeReg64, State.readReg32, shiftVal, shift32, ConditionHolds, eqFlag,
      BitVec.add_assoc]
    split <;> simp_all [BitVec.sub_eq_add_neg]
  have add32 (a b : BitVec 32) : (AddWithCarry32 a b false).fst = a + b := by
    simp only [AddWithCarry32]
    bv_decide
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
    tableReadable, layerReadable, masterReadable, masterWritable, add32, BitVec.add_assoc]
  let source := s.mem.read8 (s.mem.read64 (s.regs.regs 20#5 + 272#64) +
      ((s.regs.regs 1#5).truncate 32).zeroExtend 64)
  have sourceKnown := eqUnknown source
  change (AddWithCarry32 (source.zeroExtend 32) 4294967040#32 true).snd.z = _ at sourceKnown
  dsimp only [source] at sourceKnown
  simp only [sourceKnown]
  by_cases unknown : source = 255#8
  · dsimp only [source] at unknown
    simp [unknown, shiftVal, shift32, masterReadable, masterWritable, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
  · dsimp only [source] at unknown
    simp [unknown, shiftVal, shift32, masterReadable, masterWritable, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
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
        masterReadable, masterWritable, unknown, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
    · dsimp only [destination] at destUnknown
      simp [destUnknown, State.readReg32, RegFile.read, shiftVal, shift32,
        masterReadable, masterWritable, unknown, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
      simp only [skips]
      by_cases lt : destination.ult source = true <;> simp [source, destination] at lt <;> simp [lt, masterWritable, State.setMem, State.advancePC, State.setPC, add32, BitVec.add_assoc, BitVec.add_sub_cancel]


  all_goals simp only [BitVec.add_sub_cancel]



set_option maxHeartbeats 1200000 in
theorem vectorBodyFrame (s : State)
    (rl : s.mem.canRead (address s 6#5) 8 = true)
    (rm : s.mem.canRead (address s 19#5) 8 = true)
    (wr : s.mem.canWrite (address s 19#5) 8 = true) :
    let t := mergeWords.foldl step s
    t.regs = s.regs ∧ t.status = s.status ∧ t.pc = s.pc + 32 := by
  simp [address, State.readReg64, State.readReg] at rl rm wr
  simp only [mergeWords, List.foldl_cons, List.foldl_nil, movi, loadLayer, loadMaster, addLayer,
    addMaster, umax, sub, storeMaster]
  simp (config := { ground := true }) [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, offset, evalAddrMode, extendVal, SimdMemSize.bytes, State.writeVReg128,
    State.readVReg128, VRegFile.read, VRegFile.write, State.advancePC, State.setPC, State.setMem,
    State.readReg64, State.readReg, rl, rm, wr, BitVec.add_assoc]

theorem vectorTailFrame (s : State) :
    let t := vectorTail s
    t.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 6#5) ∧
    t.readReg64 (.gpr 12#5) = s.readReg64 (.gpr 12#5) ∧
    t.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) ∧ t.status = s.status := by
  simp only [vectorTail, List.foldl_cons, List.foldl_nil, advanceColumn, advanceVisit, cmpVisit, branchVisit]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg64, State.readReg, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    State.advancePC, State.setPC, State.setPState, ConditionHolds, unsignedCarry, BitVec.add_assoc]
  split <;> simp [State.readReg64, State.readReg, RegFile.read]

private theorem scalarMachinePrefixAppend (s : State) (n m : Nat) :
    scalarMachinePrefix (scalarMachinePrefix s n) m = scalarMachinePrefix s (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [scalarMachinePrefix, ih] <;> rfl

set_option maxHeartbeats 650000 in
theorem scalarMachineBlockPC (s : State) (layer master : BitVec 64) (n : Nat)
    (finish : (column s).toNat + n < (s.readReg32 (.gpr 9#5)).toNat)
    (frames : ∀ i < n, scalarLive (scalarMachinePrefix s i) = entryFrame s i)
    (facts : scalarAddressesAndPermissions s layer master n) :
    (scalarMachinePrefix s n).pc = s.pc := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t := scalarMachinePrefix s n
    have live := frames n (by omega)
    have col := congrArg Prod.fst live
    change t.readReg64 (.gpr 1#5) = column s + BitVec.ofNat 64 n at col
    have limit := congrArg (fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => v.2.1) live
    change t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) at limit
    have col32 : t.readReg32 (.gpr 1#5) = (column s + BitVec.ofNat 64 n).truncate 32 := by
      change (t.readReg64 (.gpr 1#5)).truncate 32 = _
      rw [col]
    have limit32 : t.readReg32 (.gpr 9#5) = s.readReg32 (.gpr 9#5) := by
      change (t.readReg64 (.gpr 9#5)).truncate 32 = (s.readReg64 (.gpr 9#5)).truncate 32
      rw [limit]
    have ne : t.readReg32 (.gpr 9#5) ≠ t.readReg32 (.gpr 1#5) + 1 := by
      rw [col32, limit32]
      intro eq
      have bound := (s.readReg32 (.gpr 9#5)).isLt
      have value := congrArg BitVec.toNat eq
      simp [BitVec.toNat_add] at value
      omega
    obtain ⟨_, _, slot, loadL, loadM, storeM⟩ := facts n (by omega)
    change (scalarIteration t).pc = s.pc
    rw [scalarIterationPC t slot loadL loadM storeM, if_neg ne]
    exact ih (by omega) (fun i hi => frames i (by omega)) (fun i hi => facts i (by omega))

/-! Repeated visits over the vectorized part of a guarded row. -/

private def vectorVisit (s : State) : State := vectorTail (mergeWords.foldl step s)

private def vectorMachinePrefix (s : State) : Nat → State
  | 0 => s
  | n + 1 => vectorVisit (vectorMachinePrefix s n)

private structure VectorAccess (s : State) : Prop where
  rdLayer : s.mem.canRead (address s 6#5) 8 = true
  rdMaster : s.mem.canRead (address s 19#5) 8 = true
  wrMaster : s.mem.canWrite (address s 19#5) 8 = true

private theorem vectorVisitEffect (s : State) (access : VectorAccess s) :
    let t := vectorVisit s
    let count := s.readReg64 (.gpr 11#5) + 1
    t.mem = (mergeWords.foldl step s).mem ∧
    t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) + 8 ∧
    t.readReg64 (.gpr 11#5) = count ∧ t.readReg64 (.gpr 12#5) = s.readReg64 (.gpr 12#5) ∧
    t.pc = if count.ult (s.readReg64 (.gpr 12#5)) then s.pc else s.pc + 48 := by
  let u := mergeWords.foldl step s
  obtain ⟨regs, _, pc⟩ := vectorBodyFrame s access.rdLayer access.rdMaster access.wrMaster
  have register (i : BitVec 5) : u.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
    simp only [State.readReg64, State.readReg]
    rw [show u.regs = s.regs from regs]
  obtain ⟨col, visit, mem, next⟩ := tailEffect u
  obtain ⟨_, limit, _, _⟩ := vectorTailFrame u
  change u.pc = s.pc + 32 at pc
  refine ⟨mem, col.trans ?_, visit.trans ?_, limit.trans (register 12#5), ?_⟩
  · rw [register]
  · rw [register]
  · change (vectorTail u).pc = _
    rw [next, register, register, pc]
    simp [BitVec.add_assoc, BitVec.add_sub_cancel]


private theorem vectorRemainderFrame (s : State) (n : Nat)
    (access : ∀ i < n, VectorAccess (vectorMachinePrefix s i)) :
    let t := vectorMachinePrefix s n
    t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) ∧
    t.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) := by
  have tail (u : State) :
      (vectorTail u).readReg64 (.gpr 9#5) = u.readReg64 (.gpr 9#5) ∧
      (vectorTail u).readReg64 (.gpr 20#5) = u.readReg64 (.gpr 20#5) := by
    simp only [vectorTail, List.foldl_cons, List.foldl_nil, advanceColumn, advanceVisit, cmpVisit, branchVisit]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, State.setPState, ConditionHolds, unsignedCarry, BitVec.add_assoc]
    split <;> simp [State.readReg64, State.readReg, RegFile.read]
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let u := vectorMachinePrefix s n
    let v := mergeWords.foldl step u
    obtain ⟨first, second⟩ := ih (fun i hi => access i (by omega))
    have perms := access n (by omega)
    have regs : v.regs = u.regs := (vectorBodyFrame u perms.rdLayer perms.rdMaster perms.wrMaster).1
    have reg (i : BitVec 5) : v.readReg64 (.gpr i) = u.readReg64 (.gpr i) := by
      simp only [State.readReg64, State.readReg, regs]
    exact ⟨(tail v).1.trans ((reg _).trans first), (tail v).2.trans ((reg _).trans second)⟩

theorem vectorMachineControl (s : State) (n count : Nat)
    (positive : 0 < count) (fits : count < 2^64) (progress : n ≤ count)
    (start : s.readReg64 (.gpr 11#5) = 0)
    (limit : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 count)
    (accesses : ∀ i < n, VectorAccess (vectorMachinePrefix s i)) :
    let t := vectorMachinePrefix s n
    t.readReg64 (.gpr 11#5) = BitVec.ofNat 64 n ∧
    t.readReg64 (.gpr 12#5) = BitVec.ofNat 64 count ∧
    t.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) + BitVec.ofNat 64 (8 * n) ∧
    t.pc = if n < count then s.pc else s.pc + 48 := by
  induction n with
  | zero => simp [vectorMachinePrefix, start, limit, positive]
  | succ n ih =>
    obtain ⟨rank, bound, col, pc⟩ := ih (by omega) (fun i hi => accesses i (by omega))
    let u := vectorMachinePrefix s n
    obtain ⟨_, nextCol, nextRank, nextBound, nextPC⟩ := vectorVisitEffect u (accesses n (by omega))
    change u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 n at rank
    change u.readReg64 (.gpr 12#5) = BitVec.ofNat 64 count at bound
    change u.readReg64 (.gpr 1#5) = _ at col
    change u.pc = _ at pc
    have head : u.pc = s.pc := by rw [pc, if_pos (by omega : n < count)]
    rw [rank] at nextRank
    rw [bound] at nextBound
    rw [col] at nextCol
    rw [rank, bound, head] at nextPC
    refine ⟨?_, nextBound, ?_, ?_⟩
    · change (vectorVisit u).readReg64 (.gpr 11#5) = _
      rw [nextRank, BitVec.ofNat_add]
      rfl
    · change (vectorVisit u).readReg64 (.gpr 1#5) = _
      rw [nextCol, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · have add : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := by
        simp [BitVec.ofNat_add]
      rw [add] at nextPC
      have test : (BitVec.ofNat 64 (n + 1)).ult (BitVec.ofNat 64 count) = true ↔ n + 1 < count := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        omega
      change (vectorVisit u).pc = _
      rw [nextPC]
      simp only [test]

private structure VisitConditions (s r : State) (width : BitVec 64) : Prop where
  colEq : r.readReg64 (.gpr 1#5) = column s
  colZext : s.readReg64 (.gpr 1#5) = column s
  layerEq : r.readReg64 (.gpr 6#5) = s.mem.read64 (tableSlot s)
  masterEq : r.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5)
  colBound : (column s).toNat + 8 < 2^32
  layerBound : (r.readReg64 (.gpr 6#5)).toNat < 2^48
  masterBound : (r.readReg64 (.gpr 19#5)).toNat < 2^48
  widthBound : width.toNat < 2^32
  guard : (r.readReg64 (.gpr 6#5) + width + 8).toNat ≤ (r.readReg64 (.gpr 19#5)).toNat
  slotApart : ∀ i < 8, ∀ j < 8, cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j
  slotRead : s.mem.canRead (tableSlot s) 8 = true
  access : VectorAccess r

theorem repeatedVisitMemory (s r : State) (width : BitVec 64) (n : Nat)
    (memory : s.mem = r.mem)
    (visits : ∀ i < n, VisitConditions (scalarMachinePrefix s (8 * i)) (vectorMachinePrefix r i) width) :
    (vectorMachinePrefix r n).mem = (scalarMachinePrefix s (8 * n)).mem := by
  induction n with
  | zero => exact memory.symm
  | succ n ih =>
    let u := scalarMachinePrefix s (8 * n)
    let v := vectorMachinePrefix r n
    have mem : u.mem = v.mem := (ih (fun i h => visits i (by omega))).symm
    have c := visits n (by omega)
    change VisitConditions u v width at c
    have equal := guardedVisitFullMemory u v width mem c.colEq c.colZext c.layerEq c.masterEq
      c.colBound c.layerBound c.masterBound c.widthBound c.guard c.slotApart c.slotRead
      c.access.rdLayer c.access.rdMaster c.access.wrMaster
    have vm := (vectorVisitEffect v c.access).1
    change (vectorVisit v).mem = (scalarMachinePrefix s (8 * (n + 1))).mem
    rw [vm, equal, scalarMachinePrefixAppend s (8 * n) 8]
    rw [Nat.mul_succ]


private theorem readWindow (m : Memory) (base : BitVec 64) (total off len : Nat)
    (within : off + len ≤ total) (readable : m.canRead base total = true) :
    m.canRead (cellAddress base off) len = true := by
  apply canRead_of_bytes m len
  intro i hi
  have one := canReadByte m base total (off + i) (by omega) readable
  simpa only [cellAddress, BitVec.ofNat_add, BitVec.add_assoc] using one

private theorem canWriteOfBytes (m : Memory) : ∀ (n : Nat) (base : BitVec 64),
    (∀ i < n, m.canWrite (cellAddress base i) 1 = true) → m.canWrite base n = true
  | 0, _, _ => rfl
  | n + 1, base, hw => by
    have first := hw 0 (by omega)
    have rest := canWriteOfBytes m n (base + 1#64) (fun i hi => by
      have next := hw (1 + i) (by omega)
      simpa only [cellAddress, BitVec.ofNat_add, BitVec.add_assoc] using next)
    simp only [cellAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Memory.canWrite,
      Memory.allPerm, Bool.and_true] at first
    simp only [Memory.canWrite] at rest
    simp only [Memory.canWrite, Memory.allPerm, first, rest, Bool.and_true]

private theorem writeWindow (m : Memory) (base : BitVec 64) (total off len : Nat)
    (within : off + len ≤ total) (writable : m.canWrite base total = true) :
    m.canWrite (cellAddress base off) len = true := by
  apply canWriteOfBytes m len
  intro i hi
  have one := canWriteByte m base total (off + i) (by omega) writable
  simpa only [cellAddress, BitVec.ofNat_add, BitVec.add_assoc] using one

private structure RowMemoryInput (s r : State) (width : BitVec 64) : Prop where
  memory : s.mem = r.mem
  columnEq : r.readReg64 (.gpr 1#5) = column s
  scalarZext : s.readReg64 (.gpr 1#5) = column s
  layerEq : r.readReg64 (.gpr 6#5) = s.mem.read64 (tableSlot s)
  masterEq : r.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5)
  rowFits : (column s).toNat + width.toNat < 2^32
  layerBound : (r.readReg64 (.gpr 6#5)).toNat < 2^48
  masterBound : (r.readReg64 (.gpr 19#5)).toNat < 2^48
  below : (r.readReg64 (.gpr 6#5) + width + 8).toNat ≤ (r.readReg64 (.gpr 19#5)).toNat
  slotApart : ∀ i < 8, ∀ j < width.toNat, cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j
  slotRead : s.mem.canRead (tableSlot s) 8 = true
  layerRead : r.mem.canRead (address r 6#5) width.toNat = true
  masterRead : r.mem.canRead (address r 19#5) width.toNat = true
  masterWrite : r.mem.canWrite (address r 19#5) width.toNat = true

private structure RowPrefix (s r : State) (n : Nat) : Prop where
  memory : (scalarMachinePrefix s (8 * n)).mem = (vectorMachinePrefix r n).mem
  mono : MemMono r.mem (vectorMachinePrefix r n).mem
  table : (scalarMachinePrefix s (8 * n)).mem.read64 (tableSlot s) = s.mem.read64 (tableSlot s)
  live : scalarLive (scalarMachinePrefix s (8 * n)) = entryFrame s (8 * n)
  layer : (vectorMachinePrefix r n).readReg64 (.gpr 6#5) = r.readReg64 (.gpr 6#5)
  master : (vectorMachinePrefix r n).readReg64 (.gpr 19#5) = r.readReg64 (.gpr 19#5)
  col : (vectorMachinePrefix r n).readReg64 (.gpr 1#5) = cellAddress (column s) (8 * n)

private theorem initialRow (s r : State) (width : BitVec 64) (entry : RowMemoryInput s r width) :
    RowPrefix s r 0 := by
  refine ⟨entry.memory, MemMono.refl _, rfl, ?_, rfl, rfl, ?_⟩
  · simp [scalarMachinePrefix, scalarLive, entryFrame, entry.scalarZext]
  · simpa [vectorMachinePrefix, cellAddress] using entry.columnEq

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1600000 in
private theorem rowStep (s r : State) (width : BitVec 64) (n : Nat)
    (entry : RowMemoryInput s r width)
    (within : 8 * (n + 1) ≤ width.toNat)
    (progress : RowPrefix s r n) :
    let u := scalarMachinePrefix s (8 * n)
    let v := vectorMachinePrefix r n
    VisitConditions u v width ∧ RowPrefix s r (n + 1) := by
  let u := scalarMachinePrefix s (8 * n)
  let v := vectorMachinePrefix r n
  have rowBound := entry.rowFits
  have vr6 : v.readReg64 (.gpr 6#5) = r.readReg64 (.gpr 6#5) := progress.layer
  have vr19 : v.readReg64 (.gpr 19#5) = r.readReg64 (.gpr 19#5) := progress.master
  have vr1 : v.readReg64 (.gpr 1#5) = cellAddress (column s) (8 * n) := progress.col
  have smem : u.mem = v.mem := progress.memory
  have columnSum : (cellAddress (column s) (8 * n)).toNat = (column s).toNat + 8 * n := by
    simp [cellAddress, BitVec.toNat_add]
    omega
  have columnBound : (cellAddress (column s) (8 * n)).toNat + 8 < 2^32 := by
    rw [columnSum]
    have h := entry.rowFits
    omega
  have scalarCol := congrArg Prod.fst progress.live
  change u.readReg64 (.gpr 1#5) = cellAddress (column s) (8 * n) at scalarCol
  have col : column u = cellAddress (column s) (8 * n) := by
    unfold column
    rw [scalarCol]
    apply BitVec.eq_of_toNat_eq
    have fits : (cellAddress (column s) (8 * n)).toNat < 2^32 := by omega
    change (BitVec.setWidth 64 (BitVec.setWidth 32
      (cellAddress (column s) (8 * n)))).toNat = (cellAddress (column s) (8 * n)).toNat
    generalize cellAddress (column s) (8 * n) = x at fits ⊢
    simp
    omega
  have masterS := congrArg (fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => v.2.2.1) progress.live
  change u.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) at masterS
  have slotS := congrArg (fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => v.2.2.2) progress.live
  change u.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) at slotS
  -- The table slot lies outside the destination row, so the layer base is stable.
  have slot : tableSlot u = tableSlot s := by simp only [tableSlot, slotS]
  have pointer : u.mem.read64 (tableSlot u) = s.mem.read64 (tableSlot s) := by
    rw [slot]
    exact progress.table
  have layerAddr : address v 6#5 = cellAddress (address r 6#5) (8 * n) := by
    simp only [address, vr6, vr1, entry.columnEq, cellAddress, BitVec.add_assoc]
  have masterAddr : address v 19#5 = cellAddress (address r 19#5) (8 * n) := by
    simp only [address, vr19, vr1, entry.columnEq, cellAddress, BitVec.add_assoc]
  have initialMaster : address r 19#5 = masterCell s := by
    simp only [address, masterCell, entry.masterEq, entry.columnEq]
  have currentMaster : masterCell u = cellAddress (masterCell s) (8 * n) := by
    simp [masterCell, masterS, col, cellAddress, BitVec.add_assoc]
  have disjointSlot : ∀ i < 8, ∀ j < 8, cellAddress (tableSlot u) i ≠ cellAddress (masterCell u) j := by
    intro i hi j hj
    rw [slot, currentMaster]
    simpa [cellAddress, BitVec.ofNat_add, BitVec.add_assoc] using
      entry.slotApart i hi (8 * n + j) (by omega)
  have monoU : MemMono s.mem u.mem := by rw [entry.memory, progress.memory]; exact progress.mono
  have accesses : VectorAccess v := by
    constructor
    · rw [layerAddr]
      exact readSpanMono progress.mono _ _ (readWindow r.mem _ _ _ _ within entry.layerRead)
    · rw [masterAddr]
      exact readSpanMono progress.mono _ _ (readWindow r.mem _ _ _ _ within entry.masterRead)
    · rw [masterAddr]
      have every : ∀ i < 8, v.mem.canWrite
          (cellAddress (cellAddress (address r 19#5) (8 * n)) i) 1 = true :=
        fun i hi => progress.mono.canWrite1
          (canWriteByte _ _ _ _ hi (writeWindow r.mem _ _ _ _ within entry.masterWrite))
      exact canWriteOfBytes v.mem 8 _ every
  have c : VisitConditions u v width := by
    refine ⟨progress.col.trans col.symm, scalarCol.trans col.symm, ?_, ?_, by simpa only [col] using columnBound, ?_, ?_, ?_, ?_,
      disjointSlot, ?_, accesses⟩
    · exact progress.layer.trans (entry.layerEq.trans pointer.symm)
    · exact progress.master.trans (entry.masterEq.trans masterS.symm)
    · simpa only [vr6] using entry.layerBound
    · simpa only [vr19] using entry.masterBound
    · have h := entry.rowFits
      omega
    · simpa only [vr6, vr19] using entry.below
    · rw [slot]
      exact readSpanMono monoU _ _ entry.slotRead
  refine ⟨c, ?_⟩
  let nextU := scalarMachinePrefix u 8
  let nextV := vectorVisit v
  have scalarStep : scalarMachinePrefix s (8 * (n + 1)) = nextU := by
    rw [Nat.mul_succ]
    exact (scalarMachinePrefixAppend s (8 * n) 8).symm
  have vectorStep : vectorMachinePrefix r (n + 1) = nextV := rfl
  have mem := guardedVisitFullMemory u v width progress.memory c.colEq c.colZext c.layerEq c.masterEq
    c.colBound c.layerBound c.masterBound c.widthBound c.guard c.slotApart c.slotRead
    accesses.rdLayer accesses.rdMaster accesses.wrMaster
  have layerCellEq : layerCell u = address v 6#5 := by
    simp only [layerCell, address, c.layerEq, c.colEq]
  have masterCellEq : masterCell u = address v 19#5 := by
    simp only [masterCell, address, c.masterEq, c.colEq]
  have layerRead := accesses.rdLayer
  have masterRead := accesses.rdMaster
  have masterWrite := accesses.wrMaster
  rw [← smem, ← layerCellEq] at layerRead
  rw [← smem, ← masterCellEq] at masterRead masterWrite
  obtain ⟨live, updated, _⟩ := cursorSpanFacts u 8 8 (by decide) c.colZext c.colBound c.slotApart
    c.slotRead layerRead masterRead masterWrite
  obtain ⟨vectorMem, vectorCol, _, _, _⟩ := vectorVisitEffect v accesses
  obtain ⟨vectorRegs, _, _⟩ := vectorBodyFrame v accesses.rdLayer accesses.rdMaster accesses.wrMaster
  have ⟨preservedLayer, _, preservedMaster, _⟩ := vectorTailFrame (mergeWords.foldl step v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scalarStep, vectorStep]
    change nextU.mem = _
    exact mem.symm.trans vectorMem.symm
  · rw [vectorStep]
    change MemMono r.mem nextV.mem
    rw [vectorMem, mem, updated]
    have fromStart : MemMono r.mem u.mem := by rw [progress.memory]; exact progress.mono
    exact fromStart.trans (scalarPrefixMono _ _ _ _)
  · rw [scalarStep]
    change nextU.mem.read64 (tableSlot s) = _
    rw [show nextU.mem = _ from updated, ← slot,
      scalarPrefixPointerN _ _ _ _ 8 8 (by decide) c.slotApart, pointer, slot]
  · rw [scalarStep]
    change scalarLive nextU = entryFrame s (8 * (n + 1))
    rw [show scalarLive nextU = _ from live]
    have finishReg := congrArg (fun (v : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => v.2.1) progress.live
    change u.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) at finishReg
    simp [entryFrame, col, masterS, slotS, finishReg, cellAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [vectorStep]
    change (vectorTail (mergeWords.foldl step v)).readReg64 (.gpr 6#5) = _
    rw [preservedLayer]
    change (mergeWords.foldl step v).regs.read 6#5 = _
    rw [vectorRegs]
    exact progress.layer
  · rw [vectorStep]
    change (vectorTail (mergeWords.foldl step v)).readReg64 (.gpr 19#5) = _
    rw [preservedMaster]
    change (mergeWords.foldl step v).regs.read 19#5 = _
    rw [vectorRegs]
    exact progress.master
  · rw [vectorStep]
    change nextV.readReg64 (.gpr 1#5) = _
    rw [vectorCol, progress.col]
    simp [cellAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]


theorem guardedRowData (s r : State) (width : BitVec 64) (n : Nat)
    (within : 8 * n ≤ width.toNat) (entry : RowMemoryInput s r width) :
    RowPrefix s r n ∧
    (∀ i < n, VisitConditions (scalarMachinePrefix s (8 * i)) (vectorMachinePrefix r i) width) := by
  have invariant : RowPrefix s r n ∧
      (∀ i < n, VisitConditions (scalarMachinePrefix s (8 * i)) (vectorMachinePrefix r i) width) := by
    induction n with
    | zero =>
      refine ⟨initialRow s r width entry, ?_⟩
      intro i hi
      omega
    | succ n ih =>
      obtain ⟨before, earlier⟩ := ih (by omega)
      obtain ⟨visit, after⟩ := rowStep s r width n entry within before
      refine ⟨after, ?_⟩
      intro i hi
      by_cases eq : i = n
      · subst i
        exact visit
      · exact earlier i (by omega)
  exact invariant


set_option maxHeartbeats 1200000 in
private theorem scalarVisitReturns (s r : State) {width : BitVec 64} (memory : s.mem = r.mem)
    (visit : VisitConditions s r width)
    (beforeLimit : (column s).toNat + 8 < (s.readReg32 (.gpr 9#5)).toNat) :
    (scalarMachinePrefix s 8).pc = s.pc := by
  have source : address r 6#5 = layerCell s := by
    simp only [address, layerCell, visit.layerEq, visit.colEq]
  have target : address r 19#5 = masterCell s := by
    simp only [address, masterCell, visit.masterEq, visit.colEq]
  have rl := visit.access.rdLayer
  have rm := visit.access.rdMaster
  have wr := visit.access.wrMaster
  rw [← memory, source] at rl
  rw [← memory, target] at rm wr
  have facts (n : Nat) (n8 : n ≤ 8) :=
    cursorSpanFacts s n 8 n8 visit.colZext visit.colBound visit.slotApart visit.slotRead rl rm wr
  exact scalarMachineBlockPC s _ _ 8 beforeLimit
    (fun i hi => (facts i (by omega)).1) (facts 8 (by decide)).2.2

set_option maxHeartbeats 1600000 in
theorem scalarRowVectorPartPC (s r : State) (width : BitVec 64) (n : Nat)
    (strict : 8 * n < width.toNat)
    (limit : (s.readReg32 (.gpr 9#5)).toNat = (column s).toNat + width.toNat)
    (entry : RowMemoryInput s r width) :
    (scalarMachinePrefix s (8 * n)).pc = s.pc := by
  have invariant : RowPrefix s r n ∧ (scalarMachinePrefix s (8 * n)).pc = s.pc := by
    induction n with
    | zero => exact ⟨initialRow s r width entry, rfl⟩
    | succ n ih =>
      have small : 8 * n < width.toNat := by omega
      obtain ⟨before, pc⟩ := ih small
      obtain ⟨visit, after⟩ := rowStep s r width n entry (by omega) before
      let u := scalarMachinePrefix s (8 * n)
      let v := vectorMachinePrefix r n
      have colReg := congrArg Prod.fst before.live
      change u.readReg64 (.gpr 1#5) = cellAddress (column s) (8 * n) at colReg
      have col : column u = cellAddress (column s) (8 * n) :=
        visit.colZext.symm.trans colReg
      have finishReg := congrArg (fun (regs : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) =>
        regs.2.1) before.live
      change u.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) at finishReg
      have finish : u.readReg32 (.gpr 9#5) = s.readReg32 (.gpr 9#5) := by
        change (u.readReg64 (.gpr 9#5)).truncate 32 = (s.readReg64 (.gpr 9#5)).truncate 32
        rw [finishReg]
      have beforeLimit : (column u).toNat + 8 < (u.readReg32 (.gpr 9#5)).toNat := by
        rw [col, finish, limit]
        simp [cellAddress, BitVec.toNat_add]
        omega
      refine ⟨after, ?_⟩
      rw [Nat.mul_succ, ← scalarMachinePrefixAppend]
      exact (scalarVisitReturns u v before.memory visit beforeLimit).trans pc
  exact invariant.2

theorem guardedRowPhase (s r : State) (width : BitVec 64) (count : Nat)
    (positive : 0 < count)
    (strict : 8 * count < width.toNat)
    (limit : (s.readReg32 (.gpr 9#5)).toNat = (column s).toNat + width.toNat)
    (index : r.readReg64 (.gpr 11#5) = 0)
    (countRegister : r.readReg64 (.gpr 12#5) = BitVec.ofNat 64 count)
    (entry : RowMemoryInput s r width)
    (sameLimit : s.readReg64 (.gpr 9#5) = r.readReg64 (.gpr 9#5))
    (sameTable : s.readReg64 (.gpr 20#5) = r.readReg64 (.gpr 20#5)) :
    let scalar := scalarMachinePrefix s (8 * count)
    let vector := vectorMachinePrefix r count
    vector.mem = scalar.mem ∧ scalar.pc = s.pc ∧ vector.pc = r.pc + 48 ∧
      vector.readReg64 (.gpr 9#5) = r.readReg64 (.gpr 9#5) ∧
      vector.readReg64 (.gpr 20#5) = r.readReg64 (.gpr 20#5) ∧
      scalarLive scalar = scalarLive vector := by
  obtain ⟨row, conditions⟩ := guardedRowData s r width count (by omega) entry
  have controls := vectorMachineControl r count count positive
    (by have h := width.isLt; omega) (by omega) index countRegister
    (fun i hi => (conditions i hi).access)
  have vectorPC := controls.2.2.2
  simp at vectorPC
  obtain ⟨limitReg, tableReg⟩ := vectorRemainderFrame r count (fun i hi => (conditions i hi).access)
  have live : scalarLive (scalarMachinePrefix s (8 * count)) = scalarLive (vectorMachinePrefix r count) := by
    rw [row.live]
    simp only [scalarLive, entryFrame, row.col, row.master, cellAddress, limitReg, tableReg,
      sameLimit, sameTable, entry.masterEq]
  exact ⟨row.memory.symm, scalarRowVectorPartPC s r width count strict limit entry, vectorPC,
    limitReg, tableReg, live⟩

theorem guardQuotientBounds (width : BitVec 64) (long : 8 < width.toNat) :
    let q := ((width - 1) >>> 3).toNat
    0 < q ∧ 8 * q < width.toNat ∧ width.toNat ≤ 8 * q + 8 := by
  have w0 := width.isLt
  simp [BitVec.toNat_sub, BitVec.toNat_ushiftRight]
  omega

end Nav2.MergeEight

namespace Nav2.MergeEight.Guard
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

/-- Execute the straight-line guard until a branch leaves it. -/
def walk : List (BitVec 32) → State → State
  | [], s => s
  | w :: rest, s =>
      let t := step s w
      if t.pc = s.pc + 4 then walk rest t else t

def guardWords : List (BitVec 32) :=
  [0x6b01013f, 0x540004c3, 0xcb01012e, 0xf10021df, 0x54000469, 0xd2e00027, 0xeb0700df,
    0x54000402, 0xeb07027f, 0x540003c2, 0x8b0e00cc, 0x9100218c, 0xeb13019f, 0x54000348,
    0xd10005cc, 0xd343fd8c, 0xd37df187, 0xeb0e00ff, 0x540002a2, 0x910020e7,
    0xeb0701df, 0x54000248, 0xd2a20007, 0xeb07019f, 0x540001e2, 0x2a0103ed, 0x5280000b]

def gp (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)
def width (s : State) := gp s 9 - gp s 1
def count (s : State) := (width s - 1) >>> 3

def admits (s : State) : Prop :=
  ¬(s.readReg32 (.gpr 9#5)).ult (s.readReg32 (.gpr 1#5)) ∧
  (8#64).ult (width s) ∧
  (gp s 6).ult 0x1000000000000#64 ∧
  (gp s 19).ult 0x1000000000000#64 ∧
  ¬(gp s 19).ult (gp s 6 + width s + 8) ∧
  ((count s) <<< 3).ult (width s) ∧
  ¬((count s <<< 3) + 8).ult (width s) ∧
  (count s).ult 0x10000000#64

private theorem sub64 (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).fst = x - y := by
  simp only [AddWithCarry64]
  bv_decide

private theorem add64 (x y : BitVec 64) :
    (AddWithCarry64 x y false).fst = x + y := by
  simp only [AddWithCarry64]
  bv_decide

private theorem carry32 (x y : BitVec 32) :
    (AddWithCarry32 x (~~~y) true).snd.c = !(x.ult y) := by
  simp only [AddWithCarry32]
  bv_decide

private theorem carry64 (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).snd.c = !(x.ult y) := by
  simp only [AddWithCarry64]
  bv_decide

private theorem zero64 (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).snd.z = (x == y) := by
  simp only [AddWithCarry64]
  bv_decide

private theorem hi64 (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).snd = y.ult x := by
  simp only [ConditionHolds, carry64, zero64]
  bv_decide

private theorem lowOrSame (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).snd = !(y.ult x) := by
  simp only [ConditionHolds, carry64, zero64]
  bv_decide

private theorem highOrSame (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).snd = !(x.ult y) := by
  simp only [ConditionHolds, carry64]

private theorem caseCC32 (x y : BitVec 32) :
    ConditionHolds .CC (AddWithCarry32 x (~~~y) true).snd = x.ult y := by
  simp [ConditionHolds, carry32]

private theorem guardInstruction00 (s : State) :
    step s 0x6b01013f = execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) s := rfl
private theorem guardInstruction01 (s : State) :
    step s 0x540004c3 = execInstWithSvc id (.bCond .CC 152) s := rfl
private theorem guardInstruction02 (s : State) :
    step s 0xcb01012e = execInstWithSvc id (.addSubShift .W64 .SUB (.gpr 14#5) (.gpr 9#5) (.gpr 1#5) .LSL 0) s := rfl
private theorem guardInstruction03 (s : State) :
    step s 0xf10021df = execInstWithSvc id (.addSubImm .W64 .SUBS .xzr (.gpr 14#5) 8 false) s := rfl
private theorem guardInstruction04 (s : State) :
    step s 0x54000469 = execInstWithSvc id (.bCond .LS 140) s := rfl
private theorem guardInstruction05 (s : State) :
    step s 0xd2e00027 = execInstWithSvc id (.moveWide .W64 .MOVZ (.gpr 7#5) 1 48) s := rfl
private theorem guardInstruction06 (s : State) :
    step s 0xeb0700df = execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 7#5) .LSL 0) s := rfl
private theorem guardInstruction07 (s : State) :
    step s 0x54000402 = execInstWithSvc id (.bCond .CS 128) s := rfl
private theorem guardInstruction08 (s : State) :
    step s 0xeb07027f = execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 7#5) .LSL 0) s := rfl
private theorem guardInstruction09 (s : State) :
    step s 0x540003c2 = execInstWithSvc id (.bCond .CS 120) s := rfl
private theorem guardInstruction10 (s : State) :
    step s 0x8b0e00cc = execInstWithSvc id (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 6#5) (.gpr 14#5) .LSL 0) s := rfl
private theorem guardInstruction11 (s : State) :
    step s 0x9100218c = execInstWithSvc id (.addSubImm .W64 .ADD (.gpr 12#5) (.gpr 12#5) 8 false) s := rfl
private theorem guardInstruction12 (s : State) :
    step s 0xeb13019f = execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr 12#5) (.gpr 19#5) .LSL 0) s := rfl
private theorem guardInstruction13 (s : State) :
    step s 0x54000348 = execInstWithSvc id (.bCond .HI 104) s := rfl
private theorem guardInstruction14 (s : State) :
    step s 0xd10005cc = execInstWithSvc id (.addSubImm .W64 .SUB (.gpr 12#5) (.gpr 14#5) 1 false) s := rfl
private theorem guardInstruction15 (s : State) :
    step s 0xd343fd8c = execInstWithSvc id (.bitfield .W64 .UBFM (.gpr 12#5) (.gpr 12#5) 3 63) s := rfl
private theorem guardInstruction16 (s : State) :
    step s 0xd37df187 = execInstWithSvc id (.bitfield .W64 .UBFM (.gpr 7#5) (.gpr 12#5) 61 60) s := rfl
private theorem guardInstruction17 (s : State) :
    step s 0xeb0e00ff = execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr 7#5) (.gpr 14#5) .LSL 0) s := rfl
private theorem guardInstruction18 (s : State) :
    step s 0x540002a2 = execInstWithSvc id (.bCond .CS 84) s := rfl
private theorem guardInstruction19 (s : State) :
    step s 0x910020e7 = execInstWithSvc id (.addSubImm .W64 .ADD (.gpr 7#5) (.gpr 7#5) 8 false) s := rfl
private theorem guardInstruction20 (s : State) :
    step s 0xeb0701df = execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr 14#5) (.gpr 7#5) .LSL 0) s := rfl
private theorem guardInstruction21 (s : State) :
    step s 0x54000248 = execInstWithSvc id (.bCond .HI 72) s := rfl
private theorem guardInstruction22 (s : State) :
    step s 0xd2a20007 = execInstWithSvc id (.moveWide .W64 .MOVZ (.gpr 7#5) 0x1000 16) s := rfl
private theorem guardInstruction23 (s : State) :
    step s 0xeb07019f = execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr 12#5) (.gpr 7#5) .LSL 0) s := rfl
private theorem guardInstruction24 (s : State) :
    step s 0x540001e2 = execInstWithSvc id (.bCond .CS 60) s := rfl
private theorem guardInstruction25 (s : State) :
    step s 0x2a0103ed = execInstWithSvc id (.logicalShift .W32 .ORR (.gpr 13#5) .xzr (.gpr 1#5) .LSL 0) s := rfl
private theorem guardInstruction26 (s : State) :
    step s 0x5280000b = execInstWithSvc id (.moveWide .W32 .MOVZ (.gpr 11#5) 0 0) s := rfl

private theorem lsProp (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).snd.c = false ∨ (AddWithCarry64 x (~~~y) true).snd.z = true) ↔
      y.ult x = false := by
  have h := lowOrSame x y
  cases c : (AddWithCarry64 x (~~~y) true).snd.c <;>
    cases z : (AddWithCarry64 x (~~~y) true).snd.z <;>
    cases lt : y.ult x <;> simp_all [ConditionHolds]

private theorem hiProp (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).snd.c = true ∧ (AddWithCarry64 x (~~~y) true).snd.z = false) ↔
      y.ult x = true := by
  have h := hi64 x y
  cases c : (AddWithCarry64 x (~~~y) true).snd.c <;>
    cases z : (AddWithCarry64 x (~~~y) true).snd.z <;>
    cases lt : y.ult x <;> simp_all [ConditionHolds]

private theorem low8 (x : BitVec 64) :
    ((AddWithCarry64 x 18446744073709551607#64 true).snd.c = false ∨
      (AddWithCarry64 x 18446744073709551607#64 true).snd.z = true) ↔ (8#64).ult x = false :=
  lsProp x 8

private theorem carryPtr (x : BitVec 64) :
    (AddWithCarry64 x 18446462598732840959#64 true).snd.c = !(x.ult 281474976710656#64) :=
  carry64 x 281474976710656

private theorem carryCap (x : BitVec 64) :
    (AddWithCarry64 x 18446744073441116159#64 true).snd.c = !(x.ult 268435456#64) :=
  carry64 x 268435456

private theorem sub1 (x : BitVec 64) :
    (AddWithCarry64 x 18446744073709551614#64 true).fst = x - 1 :=
  sub64 x 1

private theorem hiNormal (x y : BitVec 64) :
    (x.ult y = false ∧ x ≠ y) ↔ y.ult x = true := by bv_decide
private theorem lsNormal (x y : BitVec 64) :
    (x.ult y = true ∨ x = y) ↔ y.ult x = false := by bv_decide

set_option maxHeartbeats 900000 in
theorem acceptedGuard (s : State) (accept : admits s) :
    let t := walk guardWords s
    t.pc = s.pc + 108 ∧ t.mem = s.mem ∧ t.status = s.status ∧
    gp t 1 = gp s 1 ∧ gp t 6 = gp s 6 ∧ gp t 9 = gp s 9 ∧ gp t 19 = gp s 19 ∧
    gp t 20 = gp s 20 ∧ gp t 14 = width s ∧
    gp t 12 = count s ∧ gp t 11 = 0 ∧ gp t 13 = (s.readReg32 (.gpr 1#5)).zeroExtend 64 := by
  obtain ⟨nonwrap, long, layer, master, gap, countLower, countUpper, countCap⟩ := accept
  simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at nonwrap long layer master gap countLower countUpper countCap
  simp only [guardWords, walk,
    guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
    guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
    guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
    guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
    guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
    guardInstruction25, guardInstruction26]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
    caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
    lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
    gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
    State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
    nonwrap, long, layer, master, gap, countLower, countUpper, countCap]

set_option maxHeartbeats 1300000 in
theorem rejectedGuard (s : State) (reject : ¬ admits s) :
    let t := walk guardWords s
    t.pc = s.pc + 156 ∧ t.mem = s.mem ∧ t.status = s.status ∧
    gp t 1 = gp s 1 ∧ gp t 6 = gp s 6 ∧ gp t 9 = gp s 9 ∧ gp t 19 = gp s 19 ∧
    gp t 20 = gp s 20 := by
  by_cases h0 : (s.readReg32 (.gpr 9#5)).ult (s.readReg32 (.gpr 1#5)) = false
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h1 : (8#64).ult (width s) = true
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h2 : (gp s 6).ult 0x1000000000000#64 = true
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1 h2
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h3 : (gp s 19).ult 0x1000000000000#64 = true
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1 h2 h3
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h4 : (gp s 19).ult (gp s 6 + width s + 8) = false
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1 h2 h3 h4
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h5 : ((count s) <<< 3).ult (width s) = true
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h6 : ((count s <<< 3) + 8).ult (width s) = false
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  by_cases h7 : (count s).ult 0x10000000#64 = true
  case neg =>
    simp [gp, width, count, State.readReg64, State.readReg32, State.readReg, RegFile.read, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [guardWords, walk,
      guardInstruction00, guardInstruction01, guardInstruction02, guardInstruction03, guardInstruction04,
      guardInstruction05, guardInstruction06, guardInstruction07, guardInstruction08, guardInstruction09,
      guardInstruction10, guardInstruction11, guardInstruction12, guardInstruction13, guardInstruction14,
      guardInstruction15, guardInstruction16, guardInstruction17, guardInstruction18, guardInstruction19,
      guardInstruction20, guardInstruction21, guardInstruction22, guardInstruction23, guardInstruction24,
      guardInstruction25, guardInstruction26]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, evalBitfield, evalLogical, shiftVal, shift32, shift64, add64, sub64,
      caseCC32, hi64, lowOrSame, highOrSame, ConditionHolds, carry32, carry64, zero64,
      lsProp, hiProp, low8, carryPtr, carryCap, sub1, hiNormal, lsNormal,
      gp, width, count, State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc,
      admits, *]
  exact False.elim (reject ⟨Bool.eq_false_iff.mp h0, h1, h2, h3,
    Bool.eq_false_iff.mp h4, h5, Bool.eq_false_iff.mp h6, h7⟩)

end Nav2.MergeEight.Guard

namespace Nav2.MergeEight
open Arm64

private theorem guardWidthGeometry (s r : Arm64.State)
    (col : Guard.gp r 1 = column s)
    (finish : Guard.gp r 9 = (s.readReg32 (.gpr 9#5)).zeroExtend 64)
    (accept : Guard.admits r) :
    (column s).toNat + (Guard.width r).toNat = (s.readReg32 (.gpr 9#5)).toNat := by
  have order := Bool.eq_false_iff.mpr accept.1
  change ((Guard.gp r 9).truncate 32).ult ((Guard.gp r 1).truncate 32) = false at order
  rw [col, finish] at order
  simp [column, BitVec.ult] at order
  unfold Guard.width
  rw [col, finish]
  have c := (s.readReg32 (.gpr 1#5)).isLt
  have f := (s.readReg32 (.gpr 9#5)).isLt
  simp [column, Arm64.State.readReg32, BitVec.toNat_sub] at order ⊢
  omega

set_option maxHeartbeats 1500000 in
theorem acceptedRowVectorPhase (s r : Arm64.State)
    (atGuard : r.pc = 0xfd810)
    (sameMemory : s.mem = r.mem)
    (columnEq : Guard.gp r 1 = column s)
    (columnZext : s.readReg64 (.gpr 1#5) = column s)
    (limitEq : Guard.gp r 9 = (s.readReg32 (.gpr 9#5)).zeroExtend 64)
    (sameLimit : s.readReg64 (.gpr 9#5) = Guard.gp r 9)
    (sameTable : s.readReg64 (.gpr 20#5) = Guard.gp r 20)
    (layerEq : Guard.gp r 6 = s.mem.read64 (tableSlot s))
    (masterEq : Guard.gp r 19 = s.readReg64 (.gpr 19#5))
    (accept : Guard.admits r)
    (slotApart : ∀ i < 8, ∀ j < (Guard.width r).toNat,
      cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : r.mem.canRead (address r 6#5) (Guard.width r).toNat = true)
    (masterRead : r.mem.canRead (address r 19#5) (Guard.width r).toNat = true)
    (masterWrite : r.mem.canWrite (address r 19#5) (Guard.width r).toNat = true) :
    let guarded := Guard.walk Guard.guardWords r
    let visits := (Guard.count r).toNat
    let scalar := scalarMachinePrefix s (8 * visits)
    let vector := vectorMachinePrefix guarded visits
    guarded.pc = 0xfd87c ∧ vector.mem = scalar.mem ∧
      scalar.pc = s.pc ∧ vector.pc = 0xfd8ac ∧
      Guard.gp vector 9 = Guard.gp r 9 ∧ Guard.gp vector 20 = Guard.gp r 20 ∧
      scalarLive scalar = scalarLive vector ∧
      0 < (Guard.width r).toNat - 8 * visits ∧ (Guard.width r).toNat - 8 * visits ≤ 8 := by
  let t := Guard.walk Guard.guardWords r
  obtain ⟨pc, mem, _, col, layer, limit, master, table, _, visitCount, zero, _⟩ := Guard.acceptedGuard r accept
  change t.readReg64 (.gpr 1#5) = r.readReg64 (.gpr 1#5) at col
  change t.readReg64 (.gpr 6#5) = r.readReg64 (.gpr 6#5) at layer
  change t.readReg64 (.gpr 19#5) = r.readReg64 (.gpr 19#5) at master
  change t.readReg64 (.gpr 12#5) = Guard.count r at visitCount
  change t.pc = r.pc + 108 at pc
  rw [atGuard] at pc
  have rowLimit := guardWidthGeometry s r columnEq limitEq accept
  have fits := (s.readReg32 (.gpr 9#5)).isLt
  have long : 8 < (Guard.width r).toNat := by
    have h := accept.2.1
    simpa [BitVec.ult] using h
  have bounds := guardQuotientBounds (Guard.width r) long
  change 0 < (Guard.count r).toNat ∧ 8 * (Guard.count r).toNat < (Guard.width r).toNat ∧
    (Guard.width r).toNat ≤ 8 * (Guard.count r).toNat + 8 at bounds
  have col' : t.readReg64 (.gpr 1#5) = column s := col.trans columnEq
  have layer' : t.readReg64 (.gpr 6#5) = s.mem.read64 (tableSlot s) := layer.trans layerEq
  have master' : t.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) := master.trans masterEq
  have layerLow : (t.readReg64 (.gpr 6#5)).toNat < 2^48 := by
    have h := accept.2.2.1
    simpa [Guard.gp, BitVec.ult, layer] using h
  have masterLow : (t.readReg64 (.gpr 19#5)).toNat < 2^48 := by
    have h := accept.2.2.2.1
    simpa [Guard.gp, BitVec.ult, master] using h
  have below : (t.readReg64 (.gpr 6#5) + Guard.width r + 8).toNat ≤
      (t.readReg64 (.gpr 19#5)).toNat := by
    have h := accept.2.2.2.2.1
    simpa [Guard.gp, BitVec.ult, layer, master] using h
  have readsLayer : t.mem.canRead (address t 6#5) (Guard.width r).toNat = true := by
    have effective : address t 6#5 = address r 6#5 :=
      by simp only [address, layer, col]
    rw [mem, effective]
    exact layerRead
  have readsMaster : t.mem.canRead (address t 19#5) (Guard.width r).toNat = true := by
    have effective : address t 19#5 = address r 19#5 :=
      by simp only [address, master, col]
    rw [mem, effective]
    exact masterRead
  have writesMaster : t.mem.canWrite (address t 19#5) (Guard.width r).toNat = true := by
    have effective : address t 19#5 = address r 19#5 :=
      by simp only [address, master, col]
    rw [mem, effective]
    exact masterWrite
  have input : RowMemoryInput s t (Guard.width r) := by
    refine ⟨sameMemory.trans mem.symm, col', columnZext, layer', master', ?_,
      layerLow, masterLow, below, slotApart, slotRead, readsLayer, readsMaster, writesMaster⟩
    rw [rowLimit]
    exact fits
  have countRegister : t.readReg64 (.gpr 12#5) =
      BitVec.ofNat 64 (Guard.count r).toNat := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using visitCount
  obtain ⟨finalMem, scalarPC, vectorPC, vectorLimit, vectorTable, live⟩ :=
    guardedRowPhase s t (Guard.width r) (Guard.count r).toNat bounds.1 bounds.2.1
      rowLimit.symm zero countRegister input (sameLimit.trans limit.symm) (sameTable.trans table.symm)
  rw [pc] at vectorPC
  exact ⟨pc, finalMem, scalarPC, vectorPC, vectorLimit.trans limit, vectorTable.trans table,
    live, by omega, by omega⟩

private def remainderIteration (s : State) : State :=
  let beforeLayerBranch :=
    ([0xf9408a86, 0x386148ca, 0x2a0103e8, 0x11000421, 0x7103fd5f] : List (BitVec 32)).foldl step s
  let layerBranch := step beforeLayerBranch 0x540000c0
  let merged :=
    if beforeLayerBranch.pstate.z then layerBranch else
      let beforeStoreBranch :=
        ([0x38686a67, 0x7103fcff, 0x7a471142] : List (BitVec 32)).foldl step layerBranch
      let storeBranch := step beforeStoreBranch 0x54000049
      if ConditionHolds .LS beforeStoreBranch.pstate then storeBranch else step storeBranch 0x38286a6a
  step (step merged 0x6b01013f) 0x54fffe81

set_option maxHeartbeats 850000 in
private theorem collapseRemainderMemory (s : State)
    (tableReadable : s.mem.canRead (tableSlot s) 8 = true)
    (layerReadable : s.mem.canRead (layerCell s) 1 = true)
    (masterReadable : s.mem.canRead (masterCell s) 1 = true)
    (masterWritable : s.mem.canWrite (masterCell s) 1 = true) :
    (remainderIteration s).mem = scalarCell s.mem (layerCell s) (masterCell s) := by
  have tableLoad (u : State) : step u 0xf9408a86 =
      execInstWithSvc id (.ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 20#5) 272)) u := rfl
  have copyCol (u : State) : step u 0x2a0103e8 =
      execInstWithSvc id (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 1#5) .LSL 0) u := rfl
  have layerLoad (u : State) : step u 0x386148ca =
      execInstWithSvc id (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 6#5) (.gpr 1#5) .UXTW 0)) u := rfl
  have increment (u : State) : step u 0x11000421 =
      execInstWithSvc id (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1 false) u := rfl
  have cmpLayer (u : State) : step u 0x7103fd5f =
      execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 255 false) u := rfl
  have branchLayer (u : State) : step u 0x540000c0 =
      execInstWithSvc id (.bCond .EQ 24) u := rfl
  have masterLoad (u : State) : step u 0x38686a67 =
      execInstWithSvc id (.ldr .W32 .B8 false (.gpr 7#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u := rfl
  have cmpMaster (u : State) : step u 0x7103fcff =
      execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 255 false) u := rfl
  have compare (u : State) : step u 0x7a471142 =
      execInstWithSvc id (.condCompareReg .W32 true (.gpr 10#5) (.gpr 7#5) 2 .NE) u := rfl
  have branchStore (u : State) : step u 0x54000049 =
      execInstWithSvc id (.bCond .LS 8) u := rfl
  have masterStore (u : State) : step u 0x38286a6a =
      execInstWithSvc id (.str .B8 (.gpr 10#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u := rfl
  have tail (u : State) : (step (step u 0x6b01013f) 0x54fffe81).mem = u.mem := by
    change (execInstWithSvc id (.bCond .NE (-48))
      (execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) u)).mem = _
    simp [execInstWithSvc, evalAddSub, State.advancePC, State.setPC,
      State.setPState, State.writeReg, State.writeReg64]
    split <;> rfl
  unfold remainderIteration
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


private theorem remainderStoreLive (s : State) :
    scalarLive (step s 0x38286a6a) = scalarLive s := by
  change scalarLive (execInstWithSvc id
    (.str .B8 (.gpr 10#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) s) = _
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    scalarLive, State.setStatus, State.setMem, State.advancePC, State.setPC]
  split <;> simp [State.readReg64, State.readReg]

private theorem remainderCompareLive (s : State) :
    scalarLive (step s 0x7a471142) = scalarLive s := by
  change scalarLive (execInstWithSvc id
    (.condCompareReg .W32 true (.gpr 10#5) (.gpr 7#5) 2 .NE) s) = _
  simp [execInstWithSvc, evalAddSub, scalarLive, State.setPState, State.setPC, State.advancePC]
  split <;> simp [State.readReg64, State.readReg]

private theorem remainderIterationFrame (s : State) :
    scalarLive (remainderIteration s) = bump (scalarLive s) := by
  have prep1 (u : State) : scalarLive (step u 0xf9408a86) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 20#5) 272)) u) = _
    exact loadLive _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
  have prep2 (u : State) : scalarLive (step u 0x2a0103e8) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 1#5) .LSL 0) u) = _
    simp [execInstWithSvc, scalarLive, State.readReg64, State.readReg, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC,
      State.setPState, evalLogical]
  have prep3 (u : State) : scalarLive (step u 0x386148ca) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.ldr .W32 .B8 false (.gpr 10#5)
      (.RegOffset (.gpr 6#5) (.gpr 1#5) .UXTW 0)) u) = _
    exact loadLive _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
  have cmpL (u : State) : scalarLive (step u 0x7103fd5f) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 255 false) u) = _
    simp [execInstWithSvc, scalarLive, evalAddSub, State.writeReg, State.writeReg64,
      State.advancePC, State.setPState, State.setPC, State.readReg64, State.readReg]
  have branchL (u : State) : scalarLive (step u 0x540000c0) = scalarLive u := branchLive u .EQ 24
  have getMaster (u : State) : scalarLive (step u 0x38686a67) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.ldr .W32 .B8 false (.gpr 7#5)
      (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u) = _
    exact loadLive _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) rfl
  have cmpM (u : State) : scalarLive (step u 0x7103fcff) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 255 false) u) = _
    simp [execInstWithSvc, scalarLive, evalAddSub, State.writeReg, State.writeReg64,
      State.advancePC, State.setPState, State.setPC, State.readReg64, State.readReg]
  have branchS (u : State) : scalarLive (step u 0x54000049) = scalarLive u := branchLive u .LS 8
  have cmpEnd (u : State) : scalarLive (step u 0x6b01013f) = scalarLive u := by
    change scalarLive (execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) u) = _
    simp [execInstWithSvc, scalarLive, evalAddSub, State.writeReg, State.writeReg64,
      State.advancePC, State.setPState, State.setPC, State.readReg64, State.readReg]
  have branchEnd (u : State) : scalarLive (step u 0x54fffe81) = scalarLive u := branchLive u .NE (-48)
  let u := step (step (step (step (step s 0xf9408a86) 0x386148ca) 0x2a0103e8) 0x11000421) 0x7103fd5f
  let b := step u 0x540000c0
  let t := step (step (step b 0x38686a67) 0x7103fcff) 0x7a471142
  unfold remainderIteration
  simp only [branchEnd, cmpEnd, List.foldl_cons, List.foldl_nil]
  by_cases z : u.pstate.z = true
  · dsimp only [u] at z
    simp only [z, ↓reduceIte, branchL, cmpL, scalarLiveBump, prep2, prep3, prep1]
  · by_cases take : ConditionHolds .LS t.pstate = true <;>
      dsimp only [t, b, u] at z take <;>
      simp only [z, take, Bool.false_eq_true, ↓reduceIte, remainderStoreLive, branchS, remainderCompareLive, cmpM, getMaster,
        branchL, cmpL, scalarLiveBump, prep2, prep3, prep1]


set_option maxHeartbeats 850000 in
theorem remainderIterationPC (s : State)
    (tableReadable : s.mem.canRead (tableSlot s) 8 = true)
    (layerReadable : s.mem.canRead (layerCell s) 1 = true)
    (masterReadable : s.mem.canRead (masterCell s) 1 = true)
    (masterWritable : s.mem.canWrite (masterCell s) 1 = true) :
    (remainderIteration s).pc =
      if s.readReg32 (.gpr 9#5) = s.readReg32 (.gpr 1#5) + 1 then s.pc + 52 else s.pc := by
  have tableLoad (u : State) : step u 0xf9408a86 =
      execInstWithSvc id (.ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 20#5) 272)) u := rfl
  have copyCol (u : State) : step u 0x2a0103e8 =
      execInstWithSvc id (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 1#5) .LSL 0) u := rfl
  have layerLoad (u : State) : step u 0x386148ca =
      execInstWithSvc id (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 6#5) (.gpr 1#5) .UXTW 0)) u := rfl
  have increment (u : State) : step u 0x11000421 =
      execInstWithSvc id (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1 false) u := rfl
  have cmpLayer (u : State) : step u 0x7103fd5f =
      execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 255 false) u := rfl
  have branchLayer (u : State) : step u 0x540000c0 =
      execInstWithSvc id (.bCond .EQ 24) u := rfl
  have masterLoad (u : State) : step u 0x38686a67 =
      execInstWithSvc id (.ldr .W32 .B8 false (.gpr 7#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u := rfl
  have cmpMaster (u : State) : step u 0x7103fcff =
      execInstWithSvc id (.addSubImm .W32 .SUBS .xzr (.gpr 7#5) 255 false) u := rfl
  have compare (u : State) : step u 0x7a471142 =
      execInstWithSvc id (.condCompareReg .W32 true (.gpr 10#5) (.gpr 7#5) 2 .NE) u := rfl
  have branchStore (u : State) : step u 0x54000049 =
      execInstWithSvc id (.bCond .LS 8) u := rfl
  have masterStore (u : State) : step u 0x38286a6a =
      execInstWithSvc id (.str .B8 (.gpr 10#5) (.RegOffset (.gpr 19#5) (.gpr 8#5) .UXTX 0)) u := rfl
  have tail (u : State) : (step (step u 0x6b01013f) 0x54fffe81).pc =
      if u.readReg32 (.gpr 9#5) = u.readReg32 (.gpr 1#5) then u.pc + 8 else u.pc - 44 := by
    change (execInstWithSvc id (.bCond .NE (-48))
      (execInstWithSvc id (.addSubShift .W32 .SUBS .xzr (.gpr 9#5) (.gpr 1#5) .LSL 0) u)).pc = _
    have eqFlag (a b : BitVec 32) : (AddWithCarry32 a (~~~b) true).snd.z = (a == b) := by
      simp only [AddWithCarry32]
      bv_decide
    simp [execInstWithSvc, evalAddSub, State.advancePC, State.setPC, State.setPState, State.writeReg,
      State.readReg, State.writeReg64, State.readReg32, shiftVal, shift32, ConditionHolds, eqFlag,
      BitVec.add_assoc]
    split <;> simp_all [BitVec.sub_eq_add_neg]
  have add32 (a b : BitVec 32) : (AddWithCarry32 a b false).fst = a + b := by
    simp only [AddWithCarry32]
    bv_decide
  unfold remainderIteration
  rw [tail]
  simp [tableSlot, layerCell, masterCell, column, State.readReg64, State.readReg, RegFile.read] at tableReadable layerReadable masterReadable masterWritable
  simp only [List.foldl_cons, List.foldl_nil, tableLoad, copyCol, layerLoad, increment, cmpLayer,
    branchLayer, masterLoad, cmpMaster, compare, branchStore, masterStore]
  simp (config := { ground := true }) [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, extendVal, MemWidth.bytes, Memory.readSized,
    State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    State.setPState, State.advancePC, State.setPC, State.setMem, evalAddSub, evalLogical, shiftVal, shift32,
    ConditionHolds, Memory.writeSized, scalarCell, layerCell, masterCell, tableSlot, column,
    tableReadable, layerReadable, masterReadable, masterWritable, add32, BitVec.add_assoc]
  let source := s.mem.read8 (s.mem.read64 (s.regs.regs 20#5 + 272#64) +
      ((s.regs.regs 1#5).truncate 32).zeroExtend 64)
  have sourceKnown := eqUnknown source
  change (AddWithCarry32 (source.zeroExtend 32) 4294967040#32 true).snd.z = _ at sourceKnown
  dsimp only [source] at sourceKnown
  simp only [sourceKnown]
  by_cases unknown : source = 255#8
  · dsimp only [source] at unknown
    simp [unknown, shiftVal, shift32, masterReadable, masterWritable, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
  · dsimp only [source] at unknown
    simp [unknown, shiftVal, shift32, masterReadable, masterWritable, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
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
        masterReadable, masterWritable, unknown, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
    · dsimp only [destination] at destUnknown
      simp [destUnknown, State.readReg32, RegFile.read, shiftVal, shift32,
        masterReadable, masterWritable, unknown, add32, BitVec.add_assoc, BitVec.add_sub_cancel]
      simp only [skips]
      by_cases lt : destination.ult source = true <;> simp [source, destination] at lt <;> simp [lt, masterWritable, State.setMem, State.advancePC, State.setPC, add32, BitVec.add_assoc, BitVec.add_sub_cancel]


  all_goals simp only [BitVec.add_sub_cancel]





set_option maxHeartbeats 1200000 in
theorem scalarRemainderStep (s r : State)
    (memory : s.mem = r.mem) (live : scalarLive s = scalarLive r)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : s.mem.canRead (layerCell s) 1 = true)
    (masterRead : s.mem.canRead (masterCell s) 1 = true)
    (masterWrite : s.mem.canWrite (masterCell s) 1 = true) :
    let t := scalarIteration s
    let u := remainderIteration r
    t.mem = u.mem ∧ scalarLive t = scalarLive u ∧ t.pc - s.pc = u.pc - r.pc := by
  have reg1 := congrArg Prod.fst live
  change s.readReg64 (.gpr 1#5) = r.readReg64 (.gpr 1#5) at reg1
  have reg9 := congrArg (fun (g : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => g.2.1) live
  change s.readReg64 (.gpr 9#5) = r.readReg64 (.gpr 9#5) at reg9
  have reg19 := congrArg (fun (g : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => g.2.2.1) live
  change s.readReg64 (.gpr 19#5) = r.readReg64 (.gpr 19#5) at reg19
  have reg20 := congrArg (fun (g : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => g.2.2.2) live
  change s.readReg64 (.gpr 20#5) = r.readReg64 (.gpr 20#5) at reg20
  have col : column s = column r := by simp only [column, reg1]
  have slot : tableSlot s = tableSlot r := by simp only [tableSlot, reg20]
  have layer : layerCell s = layerCell r := by simp only [layerCell, memory, slot, col]
  have master : masterCell s = masterCell r := by simp only [masterCell, reg19, col]
  have slotR := slotRead
  have layerR := layerRead
  have masterR := masterRead
  have writeR := masterWrite
  rw [memory, slot] at slotR
  rw [memory, layer] at layerR
  rw [memory, master] at masterR writeR
  refine ⟨?_, ?_, ?_⟩
  · rw [collapseScalarIterationMemory s slotRead layerRead masterRead masterWrite,
      collapseRemainderMemory r slotR layerR masterR writeR, memory, layer, master]
  · rw [scalarIterationFrame, remainderIterationFrame, live]
  · rw [scalarIterationPC s slotRead layerRead masterRead masterWrite,
      remainderIterationPC r slotR layerR masterR writeR]
    have r1 : s.readReg32 (.gpr 1#5) = r.readReg32 (.gpr 1#5) := congrArg (BitVec.truncate 32) reg1
    have r9 : s.readReg32 (.gpr 9#5) = r.readReg32 (.gpr 9#5) := congrArg (BitVec.truncate 32) reg9
    rw [r1, r9]
    split <;> simp_all <;> bv_omega


private def remainderMachinePrefix (s : State) : Nat → State
  | 0 => s
  | n + 1 => remainderIteration (remainderMachinePrefix s n)

/-- After any permitted number of scalar cells, both branches preserve the
    common row registers and memory and have taken the same relative path. -/
theorem scalarRemainderPrefix (s r : State) (n : Nat)
    (memory : s.mem = r.mem) (live : scalarLive s = scalarLive r)
    (access : ∀ i < n,
      let u := scalarMachinePrefix s i
      u.mem.canRead (tableSlot u) 8 = true ∧
      u.mem.canRead (layerCell u) 1 = true ∧
      u.mem.canRead (masterCell u) 1 = true ∧ u.mem.canWrite (masterCell u) 1 = true) :
    let t := scalarMachinePrefix s n
    let u := remainderMachinePrefix r n
    t.mem = u.mem ∧ scalarLive t = scalarLive u ∧ t.pc - s.pc = u.pc - r.pc := by
  induction n with
  | zero => exact ⟨memory, live, by simp [scalarMachinePrefix, remainderMachinePrefix]⟩
  | succ n ih =>
    obtain ⟨mem, frame, pc⟩ := ih (fun i hi => access i (by omega))
    obtain ⟨rp, rl, rm, wr⟩ := access n (by omega)
    obtain ⟨nextMem, nextFrame, nextPC⟩ := scalarRemainderStep _ _ mem frame rp rl rm wr
    refine ⟨nextMem, nextFrame, ?_⟩
    simp only [scalarMachinePrefix, remainderMachinePrefix] at pc ⊢
    bv_omega


set_option maxHeartbeats 900000 in
theorem scalarMachineBlockExit (s : State) (layer master : BitVec 64) (n : Nat)
    (finish : (column s).toNat + (n + 1) = (s.readReg32 (.gpr 9#5)).toNat)
    (frames : ∀ i < n + 1, scalarLive (scalarMachinePrefix s i) = entryFrame s i)
    (facts : scalarAddressesAndPermissions s layer master (n + 1)) :
    (scalarMachinePrefix s (n + 1)).pc = s.pc + 52 := by
  let t := scalarMachinePrefix s n
  have pc : t.pc = s.pc := scalarMachineBlockPC s layer master n (by omega)
    (fun i hi => frames i (by omega)) (fun i hi => facts i (by omega))
  have live := frames n (by omega)
  have ix := congrArg Prod.fst live
  change t.readReg64 (.gpr 1#5) = column s + BitVec.ofNat 64 n at ix
  have limit := congrArg (fun (x : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => x.2.1) live
  change t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) at limit
  have col32 : t.readReg32 (.gpr 1#5) = (column s + BitVec.ofNat 64 n).truncate 32 := by
    change (t.readReg64 (.gpr 1#5)).truncate 32 = _
    rw [ix]
  have limit32 : t.readReg32 (.gpr 9#5) = s.readReg32 (.gpr 9#5) := by
    change (t.readReg64 (.gpr 9#5)).truncate 32 = (s.readReg64 (.gpr 9#5)).truncate 32
    rw [limit]
  have endHit : t.readReg32 (.gpr 9#5) = t.readReg32 (.gpr 1#5) + 1 := by
    rw [col32, limit32]
    apply BitVec.eq_of_toNat_eq
    have fits := (s.readReg32 (.gpr 9#5)).isLt
    simp [BitVec.toNat_add]
    omega
  obtain ⟨_, _, slot, rl, rm, wr⟩ := facts n (by omega)
  change (scalarIteration t).pc = s.pc + 52
  rw [scalarIterationPC t slot rl rm wr, if_pos endHit, pc]

theorem scalarRemainderExit (s r : State) (layer master : BitVec 64) (n : Nat)
    (memory : s.mem = r.mem) (live : scalarLive s = scalarLive r)
    (finish : (column s).toNat + (n + 1) = (s.readReg32 (.gpr 9#5)).toNat)
    (frames : ∀ i < n + 1, scalarLive (scalarMachinePrefix s i) = entryFrame s i)
    (facts : scalarAddressesAndPermissions s layer master (n + 1)) :
    let t := scalarMachinePrefix s (n + 1)
    let u := remainderMachinePrefix r (n + 1)
    t.mem = u.mem ∧ scalarLive t = scalarLive u ∧ t.pc = s.pc + 52 ∧ u.pc = r.pc + 52 := by
  have access (i : Nat) (hi : i < n + 1) := (facts i hi).2.2
  obtain ⟨mem, regs, relative⟩ := scalarRemainderPrefix s r (n + 1) memory live access
  have pc := scalarMachineBlockExit s layer master n finish frames facts
  refine ⟨mem, regs, pc, ?_⟩
  rw [pc] at relative
  bv_omega

private theorem splitScalarRow (s r : State) (processed n : Nat)
    (memory : (scalarMachinePrefix s processed).mem = r.mem)
    (live : scalarLive (scalarMachinePrefix s processed) = scalarLive r)
    (head : (scalarMachinePrefix s processed).pc = s.pc)
    (finish : (column s).toNat + (processed + (n + 1)) = (s.readReg32 (.gpr 9#5)).toNat)
    (initialCol : s.readReg64 (.gpr 1#5) = column s)
    (slotApart : ∀ i < 8, ∀ j < processed + (n + 1),
      cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : s.mem.canRead (layerCell s) (processed + (n + 1)) = true)
    (masterRead : s.mem.canRead (masterCell s) (processed + (n + 1)) = true)
    (masterWrite : s.mem.canWrite (masterCell s) (processed + (n + 1)) = true) :
    let u := scalarMachinePrefix s (processed + (n + 1))
    let v := remainderMachinePrefix r (n + 1)
    u.mem = v.mem ∧ scalarLive u = scalarLive v ∧ u.pc = s.pc + 52 ∧ v.pc = r.pc + 52 := by
  let t := scalarMachinePrefix s processed
  have fits : (column s).toNat + (processed + (n + 1)) < 2^32 := by
    rw [finish]
    exact (s.readReg32 (.gpr 9#5)).isLt
  have spans (i : Nat) (hi : i ≤ processed + (n + 1)) :=
    cursorSpanFacts s i (processed + (n + 1)) hi initialCol fits slotApart slotRead
      layerRead masterRead masterWrite
  have initial := (spans processed (by omega)).1
  have col : column t = column s + BitVec.ofNat 64 processed := by
    have x := congrArg Prod.fst initial
    change t.readReg64 (.gpr 1#5) = column s + BitVec.ofNat 64 processed at x
    change ((t.readReg64 (.gpr 1#5)).truncate 32).zeroExtend 64 = _
    rw [x]
    exact columnFits s processed (by omega)
  have x9 := congrArg (fun (x : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => x.2.1) initial
  have limit : t.readReg32 (.gpr 9#5) = s.readReg32 (.gpr 9#5) :=
    congrArg (fun x : BitVec 64 => x.truncate 32) x9
  have final : (column t).toNat + (n + 1) = (t.readReg32 (.gpr 9#5)).toNat := by
    rw [col, limit, ← finish]
    simp [BitVec.toNat_add]
    omega
  have frames (i : Nat) (hi : i < n + 1) :
      scalarLive (scalarMachinePrefix t i) = entryFrame t i := by
    rw [show scalarMachinePrefix t i = scalarMachinePrefix s (processed + i)
      from scalarMachinePrefixAppend s processed i]
    rw [(spans (processed + i) (by omega)).1]
    change scalarLive t = entryFrame s processed at initial
    have x19 := congrArg (fun (x : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => x.2.2.1) initial
    have x20 := congrArg (fun (x : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) => x.2.2.2) initial
    change t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) at x9
    change t.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) at x19
    change t.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) at x20
    simp [entryFrame, col, x9, x19, x20, BitVec.ofNat_add, BitVec.add_assoc]
  have facts : scalarAddressesAndPermissions t (cellAddress (layerCell s) processed)
      (cellAddress (masterCell s) processed) (n + 1) := by
    intro i hi
    obtain ⟨a, b, slot, rl, rm, wr⟩ := (spans (processed + (n + 1)) (by omega)).2.2 (processed + i) (by omega)
    rw [← scalarMachinePrefixAppend s processed i] at a b slot rl rm wr
    refine ⟨?_, ?_, slot, rl, rm, wr⟩
    · simpa [cellAddress, BitVec.ofNat_add, BitVec.add_assoc] using a
    · simpa [cellAddress, BitVec.ofNat_add, BitVec.add_assoc] using b
  have result := scalarRemainderExit t r _ _ n memory live final frames facts
  rw [show t.pc = s.pc from head] at result
  dsimp only [t] at result
  rwa [scalarMachinePrefixAppend s processed (n + 1)] at result

theorem acceptedGuardRow (s r : Arm64.State)
    (atGuard : r.pc = 0xfd810)
    (sameMemory : s.mem = r.mem)
    (columnEq : Guard.gp r 1 = column s)
    (columnZext : s.readReg64 (.gpr 1#5) = column s)
    (limitEq : Guard.gp r 9 = (s.readReg32 (.gpr 9#5)).zeroExtend 64)
    (sameLimit : s.readReg64 (.gpr 9#5) = Guard.gp r 9)
    (sameTable : s.readReg64 (.gpr 20#5) = Guard.gp r 20)
    (layerEq : Guard.gp r 6 = s.mem.read64 (tableSlot s))
    (masterEq : Guard.gp r 19 = s.readReg64 (.gpr 19#5))
    (accept : Guard.admits r)
    (slotApart : ∀ i < 8, ∀ j < (Guard.width r).toNat,
      cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : r.mem.canRead (address r 6#5) (Guard.width r).toNat = true)
    (masterRead : r.mem.canRead (address r 19#5) (Guard.width r).toNat = true)
    (masterWrite : r.mem.canWrite (address r 19#5) (Guard.width r).toNat = true) :
    let width := (Guard.width r).toNat
    let cells := width - 8 * (Guard.count r).toNat
    let u := scalarMachinePrefix s width
    let v := remainderMachinePrefix (vectorMachinePrefix (Guard.walk Guard.guardWords r)
      (Guard.count r).toNat) cells
    u.mem = v.mem ∧ scalarLive u = scalarLive v ∧ u.pc = s.pc + 52 ∧ v.pc = 0xfd8e0 := by
  obtain ⟨_, memory, scalarPC, vectorPC, _, _, live, positive, _⟩ :=
    acceptedRowVectorPhase s r atGuard sameMemory columnEq columnZext limitEq sameLimit sameTable
      layerEq masterEq accept slotApart slotRead layerRead masterRead masterWrite
  let width := (Guard.width r).toNat
  let processed := 8 * (Guard.count r).toNat
  let rest := width - processed - 1
  have sum : processed + (rest + 1) = width := by
    dsimp [processed, rest, width]
    omega
  have finish := guardWidthGeometry s r columnEq limitEq accept
  have source : address r 6#5 = layerCell s := by
    simp only [address, layerCell, show r.readReg64 (.gpr 6#5) = _ from layerEq,
      show r.readReg64 (.gpr 1#5) = _ from columnEq]
  have target : address r 19#5 = masterCell s := by
    simp only [address, masterCell, show r.readReg64 (.gpr 19#5) = _ from masterEq,
      show r.readReg64 (.gpr 1#5) = _ from columnEq]
  rw [← sameMemory, source] at layerRead
  rw [← sameMemory, target] at masterRead masterWrite
  let t := vectorMachinePrefix (Guard.walk Guard.guardWords r) (Guard.count r).toNat
  have result := splitScalarRow s t processed rest memory.symm live scalarPC
    (by rw [sum]; exact finish) columnZext
    (by rw [sum]; exact slotApart) slotRead
    (by rw [sum]; exact layerRead) (by rw [sum]; exact masterRead) (by rw [sum]; exact masterWrite)
  change t.pc = 0xfd8ac at vectorPC
  dsimp only at result ⊢
  rw [sum, vectorPC] at result
  have count : rest + 1 = width - processed := by omega
  rw [count] at result
  exact result

theorem rejectedGuardRow (s r : State) (n : Nat)
    (atGuard : r.pc = 0xfd810) (reject : ¬ Guard.admits r)
    (memory : s.mem = r.mem) (live : scalarLive s = scalarLive r)
    (initialCol : s.readReg64 (.gpr 1#5) = column s)
    (finish : (column s).toNat + (n + 1) = (s.readReg32 (.gpr 9#5)).toNat)
    (slotApart : ∀ i < 8, ∀ j < n + 1,
      cellAddress (tableSlot s) i ≠ cellAddress (masterCell s) j)
    (slotRead : s.mem.canRead (tableSlot s) 8 = true)
    (layerRead : s.mem.canRead (layerCell s) (n + 1) = true)
    (masterRead : s.mem.canRead (masterCell s) (n + 1) = true)
    (masterWrite : s.mem.canWrite (masterCell s) (n + 1) = true) :
    let u := scalarMachinePrefix s (n + 1)
    let v := remainderMachinePrefix (Guard.walk Guard.guardWords r) (n + 1)
    u.mem = v.mem ∧ scalarLive u = scalarLive v ∧ u.pc = s.pc + 52 ∧ v.pc = 0xfd8e0 := by
  let t := Guard.walk Guard.guardWords r
  obtain ⟨pc, mem, _, x1, _, x9, x19, x20⟩ := Guard.rejectedGuard r reject
  have same : scalarLive r = scalarLive t := by
    change (Guard.gp r 1, Guard.gp r 9, Guard.gp r 19, Guard.gp r 20) =
      (Guard.gp t 1, Guard.gp t 9, Guard.gp t 19, Guard.gp t 20)
    change Guard.gp t 1 = Guard.gp r 1 at x1
    change Guard.gp t 9 = Guard.gp r 9 at x9
    change Guard.gp t 19 = Guard.gp r 19 at x19
    change Guard.gp t 20 = Guard.gp r 20 at x20
    rw [x1, x9, x19, x20]
  have width : (column s).toNat + (n + 1) < 2^32 := by
    rw [finish]
    exact (s.readReg32 (.gpr 9#5)).isLt
  have spans (i : Nat) (within : i ≤ n + 1) :=
    cursorSpanFacts s i (n + 1) within initialCol width slotApart slotRead layerRead masterRead masterWrite
  obtain ⟨result, regs, oldPC, newPC⟩ :=
    scalarRemainderExit s t (layerCell s) (masterCell s) n (memory.trans mem.symm)
      (live.trans same) finish (fun i hi => (spans i (by omega)).1) (spans (n + 1) (by omega)).2.2
  change t.pc = r.pc + 156 at pc
  rw [atGuard] at pc
  rw [pc] at newPC
  exact ⟨result, regs, oldPC, newPC⟩

end Nav2.MergeEight

namespace Nav2.MergeEight.RowPrelude
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private def branchWord (right : Bool) : BitVec 32 :=
  if right then 0x540006aa else 0x540001ea

private def enterRow (s : State) (right : Bool) : State :=
  step (step (step s 0x0b090041) 0x6b16031f) (branchWord right)

private theorem addCol (s : State) :
    step s 0x0b090041 = execInstWithSvc id
      (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 2#5) (.gpr 9#5) .LSL 0) s := rfl

private theorem compareBounds (s : State) :
    step s 0x6b16031f = execInstWithSvc id
      (.addSubShift .W32 .SUBS .xzr (.gpr 24#5) (.gpr 22#5) .LSL 0) s := rfl

private theorem branchEmpty (s : State) (right : Bool) :
    step s (branchWord right) = execInstWithSvc id (.bCond .GE (if right then 212 else 60)) s := by
  cases right <;> rfl

private theorem add32 (a b : BitVec 32) :
    (AddWithCarry32 a b false).fst = a + b := by
  simp only [AddWithCarry32]
  bv_decide

private theorem signedGE (a b : BitVec 32) :
    ConditionHolds .GE (AddWithCarry32 a (~~~b) true).snd = b.sle a := by
  simp only [ConditionHolds, AddWithCarry32]
  bv_decide

theorem rowEntry (s : State) (right : Bool) :
    let t := enterRow s right
    let empty := (s.readReg32 (.gpr 22#5)).sle (s.readReg32 (.gpr 24#5))
    t.readReg64 (.gpr 1#5) = ((s.readReg32 (.gpr 2#5)) + s.readReg32 (.gpr 9#5)).zeroExtend 64 ∧
    t.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) ∧
    t.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 6#5) ∧
    t.readReg64 (.gpr 9#5) = s.readReg64 (.gpr 9#5) ∧
    t.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) ∧
    t.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = s.pc + (if empty then if right then 220 else 68 else 12) := by
  simp only [enterRow, addCol, compareBounds, branchEmpty]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, shiftVal, shift32, add32,
    State.readReg64, State.readReg32, State.readReg, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write, signedGE]
  split <;> cases right <;> simp [State.readReg64, State.readReg, BitVec.add_assoc] <;> rfl


theorem pairedEntry (s r : State)
    (leftPC : s.pc = 0xedb20) (rightPC : r.pc = 0xfd804)
    (memory : s.mem = r.mem)
    (offset : s.readReg32 (.gpr 2#5) = r.readReg32 (.gpr 2#5))
    (index : s.readReg32 (.gpr 9#5) = r.readReg32 (.gpr 9#5))
    (limit : s.readReg32 (.gpr 22#5) = r.readReg32 (.gpr 22#5))
    (start : s.readReg32 (.gpr 24#5) = r.readReg32 (.gpr 24#5)) :
    let empty := (s.readReg32 (.gpr 22#5)).sle (s.readReg32 (.gpr 24#5))
    let u := if empty then enterRow s false else step (enterRow s false) 0xd503201f
    let v := enterRow r true
    u.mem = v.mem ∧ u.readReg64 (.gpr 1#5) = v.readReg64 (.gpr 1#5) ∧
      u.pc = (if empty then 0xedb64 else 0xedb30) ∧
      v.pc = (if empty then 0xfd8e0 else 0xfd810) := by
  obtain ⟨a, _, _, _, _, _, memA, _, pcA⟩ := rowEntry s false
  obtain ⟨b, _, _, _, _, _, memB, _, pcB⟩ := rowEntry r true
  rw [← offset, ← index] at b
  rw [leftPC] at pcA
  rw [rightPC, ← limit, ← start] at pcB
  let empty := (s.readReg32 (.gpr 22#5)).sle (s.readReg32 (.gpr 24#5))
  have endA : (enterRow s false).pc = if empty then 0xedb64 else 0xedb2c := by
    by_cases h : empty <;> simpa [empty, h] using pcA
  have endB : (enterRow r true).pc = if empty then 0xfd8e0 else 0xfd810 := by
    by_cases h : empty <;> simpa [empty, h] using pcB
  have nop (u : State) : step u 0xd503201f = u.advancePC := rfl
  let u := if empty then enterRow s false else step (enterRow s false) 0xd503201f
  let v := enterRow r true
  change u.mem = v.mem ∧ u.readReg64 (.gpr 1#5) = v.readReg64 (.gpr 1#5) ∧
    u.pc = (if empty then 0xedb64 else 0xedb30) ∧
    v.pc = (if empty then 0xfd8e0 else 0xfd810)
  by_cases h : empty
  · exact ⟨by simpa only [u, if_pos h] using memA.trans (memory.trans memB.symm),
      by simpa only [u, if_pos h] using a.trans b.symm,
      by simpa only [u, if_pos h] using endA,
      endB⟩
  · have pc : (enterRow s false).pc = 0xedb2c := by simpa only [if_neg h] using endA
    exact ⟨by simpa only [u, if_neg h, nop, State.advancePC, State.setPC] using
        memA.trans (memory.trans memB.symm),
      by rw [show u = step (enterRow s false) 0xd503201f from if_neg h, nop]; exact a.trans b.symm,
      by simp only [u, if_neg h, nop, State.advancePC, State.setPC, pc]; rfl,
      endB⟩
end Nav2.MergeEight.RowPrelude

namespace Nav2.MergeEight.RowFooter
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private def footerOriginal (s : State) : State :=
  ([0x110006b5, 0x0b000129, 0x6b1502ff, 0x54fffd81] : List (BitVec 32)).foldl step s

private def footerCandidate (s : State) : State :=
  let t := ([0x110006b5, 0x0b000129, 0x6b1502ff] : List (BitVec 32)).foldl step s
  let b := step t 0x54fff8c1
  if t.pstate.z then step b 0x17ffc0a1 else b

private theorem advanceRow (s : State) : step s 0x110006b5 = execInstWithSvc id
    (.addSubImm .W32 .ADD (.gpr 21#5) (.gpr 21#5) 1 false) s := rfl
private theorem advanceIndex (s : State) : step s 0x0b000129 = execInstWithSvc id
    (.addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 0#5) .LSL 0) s := rfl
private theorem rowCompare (s : State) : step s 0x6b1502ff = execInstWithSvc id
    (.addSubShift .W32 .SUBS .xzr (.gpr 23#5) (.gpr 21#5) .LSL 0) s := rfl
private theorem oldBranch (s : State) :
    step s 0x54fffd81 = execInstWithSvc id (.bCond .NE (-80)) s := rfl
private theorem newBranch (s : State) :
    step s 0x54fff8c1 = execInstWithSvc id (.bCond .NE (-232)) s := rfl
private theorem exitBranch (s : State) :
    step s 0x17ffc0a1 = execInstWithSvc id (.b (-64892)) s := rfl

private theorem add32 (a b : BitVec 32) :
    (AddWithCarry32 a b false).fst = a + b := by
  simp only [AddWithCarry32]
  bv_decide
private theorem equal32 (a b : BitVec 32) :
    (AddWithCarry32 a (~~~b) true).snd.z = (a == b) := by
  simp only [AddWithCarry32]
  bv_decide

theorem originalFooter (s : State) :
    let t := footerOriginal s
    let row := s.readReg32 (.gpr 21#5) + 1
    t.readReg64 (.gpr 21#5) = row.zeroExtend 64 ∧
    t.readReg64 (.gpr 9#5) = (s.readReg32 (.gpr 9#5) + s.readReg32 (.gpr 0#5)).zeroExtend 64 ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = if s.readReg32 (.gpr 23#5) = row then s.pc + 16 else s.pc - 68 := by
  simp only [footerOriginal, List.foldl_cons, List.foldl_nil, advanceRow, advanceIndex, rowCompare, oldBranch]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, add32, equal32, shiftVal, shift32,
    State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, State.advancePC, State.setPState, State.setPC, ConditionHolds]
  split <;> simp_all [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> bv_omega

theorem candidateFooter (s : State) :
    let t := footerCandidate s
    let row := s.readReg32 (.gpr 21#5) + 1
    t.readReg64 (.gpr 21#5) = row.zeroExtend 64 ∧
    t.readReg64 (.gpr 9#5) = (s.readReg32 (.gpr 9#5) + s.readReg32 (.gpr 0#5)).zeroExtend 64 ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = if s.readReg32 (.gpr 23#5) = row then s.pc - 64876 else s.pc - 220 := by
  simp only [footerCandidate, List.foldl_cons, List.foldl_nil, advanceRow, advanceIndex, rowCompare,
    newBranch, exitBranch]
  simp (config := { ground := true }) [execInstWithSvc, evalAddSub, add32, equal32, shiftVal, shift32,
    State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, State.advancePC, State.setPState, State.setPC, ConditionHolds]
  split <;> simp_all [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> bv_omega


theorem pairedFooter (s r : State)
    (leftPC : s.pc = 0xedb64) (rightPC : r.pc = 0xfd8e0)
    (memory : s.mem = r.mem)
    (stride : s.readReg32 (.gpr 0#5) = r.readReg32 (.gpr 0#5))
    (index : s.readReg32 (.gpr 9#5) = r.readReg32 (.gpr 9#5))
    (row : s.readReg32 (.gpr 21#5) = r.readReg32 (.gpr 21#5))
    (limit : s.readReg32 (.gpr 23#5) = r.readReg32 (.gpr 23#5)) :
    let u := footerOriginal s
    let v := footerCandidate r
    let done := s.readReg32 (.gpr 23#5) = s.readReg32 (.gpr 21#5) + 1
    u.mem = v.mem ∧ u.readReg64 (.gpr 9#5) = v.readReg64 (.gpr 9#5) ∧
      u.readReg64 (.gpr 21#5) = v.readReg64 (.gpr 21#5) ∧
      u.pc = (if done then 0xedb74 else 0xedb20) ∧
      v.pc = (if done then 0xedb74 else 0xfd804) := by
  obtain ⟨a, b, memA, _, pcA⟩ := originalFooter s
  obtain ⟨c, d, memB, _, pcB⟩ := candidateFooter r
  rw [leftPC] at pcA
  rw [rightPC, ← row, ← limit] at pcB
  rw [← row] at c
  rw [← index, ← stride] at d
  exact ⟨memA.trans (memory.trans memB.symm), b.trans d.symm, a.trans c.symm, pcA, pcB⟩
end Nav2.MergeEight.RowFooter
