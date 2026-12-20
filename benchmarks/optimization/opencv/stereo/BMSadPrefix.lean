import BMSadStore
namespace StereoApprox
open Arm64 NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

def uabd (a b : BitVec 128) : BitVec 128 :=
  (evalSimdThreeSameExt true true 0#2 14#5 0 a b).toOption.getD 0

/-- Entry memory contract for either clone's common prefix. All addresses
are the effective addresses of its LDR, LDR, STR and LDP instructions. -/
def PrefixBounds (s : Arm64.State) (src old ring sad : BitVec 64) : Prop :=
  (∀ i < 16, (laneN (s.readVReg128 7) 8 i).toNat ≤ 62) ∧
  (∀ i < 16, (laneN (s.mem.read128 src) 8 i).toNat ≤ 62) ∧
  (∀ i < 16, (laneN (s.mem.read128 old) 8 i).toNat ≤ 62) ∧
  (∀ i < 8, (laneN (s.mem.read128 sad) 16 i).toNat ≤ 1302) ∧
  (∀ i < 8, (laneN (s.mem.read128 (sad+16#64)) 16 i).toNat ≤ 1302) ∧
  (∀ i < 32, 16 ≤ (sad + BitVec.ofNat 64 i - ring).toNat)

/-- Derive the concrete entry bounds from the short-path cap/window predicate.
The caller supplies the content witness: each SAD lane is the sum of the
outgoing cost and the other window costs. -/
theorem prefix_bounds_of_window (s : Arm64.State) (src old ring sad : BitVec 64)
    (cap window : Nat) (hc : cap ≤ 31) (hw : 1 ≤ window ∧ window ≤ 21)
    (hleft : ∀ i < 16, (laneN (s.readVReg128 7) 8 i).toNat ≤ 2*cap)
    (hright : ∀ i < 16, (laneN (s.mem.read128 src) 8 i).toNat ≤ 2*cap)
    (hout : ∀ i < 16, (laneN (s.mem.read128 old) 8 i).toNat ≤ 2*cap)
    (hcontent : ∀ i < 16, ∃ rest : Nat, rest ≤ (window-1)*62 ∧
      (laneN (s.mem.read128 (if i < 8 then sad else sad+16#64)) 16 (i%8)).toNat =
        rest + (laneN (s.mem.read128 old) 8 i).toNat)
    (hsep : ∀ i < 32, 16 ≤ (sad + BitVec.ofNat 64 i - ring).toNat) :
    PrefixBounds s src old ring sad := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hsep⟩
  · intro i hi; have := hleft i hi; omega
  · intro i hi; have := hright i hi; omega
  · intro i hi; have := hout i hi; omega
  · intro i hi
    obtain ⟨rest, hr, he⟩ := hcontent i (by omega)
    rw [ite_eq_left hi, Nat.mod_eq_of_lt hi] at he
    have := hout i (by omega); omega
  · intro i hi
    obtain ⟨rest, hr, he⟩ := hcontent (i+8) (by omega)
    have hmod : (i+8)%8 = i := by omega
    rw [ite_eq_right (by omega), hmod] at he
    have := hout (i+8) (by omega); omega

/-- Prefix read/write dataflow, including the ring store before the SAD load. -/
def prefixResult (s : Arm64.State) (src old ring sad : BitVec 64) : Arm64.State :=
  let incoming := uabd (s.readVReg128 7) (s.mem.read128 src)
  let m := s.mem.write128 ring incoming
  ((((s.writeVReg128 16 incoming).writeVReg128 17 (s.mem.read128 old)).setMem m).writeVReg128 18
    (m.read128 sad)).writeVReg128 19 (m.read128 (sad+16#64))

/-- Actual incoming/outgoing and SAD lane ranges at the arithmetic entry. -/
theorem prefix_ranges (s : Arm64.State) (src old ring sad : BitVec 64)
    (h : PrefixBounds s src old ring sad) : ArithmeticRanges (prefixResult s src old ring sad) := by
  obtain ⟨hz, hx, hy, hl, hh, hd⟩ := h
  have hm := ring_store_preserves_sad s.mem ring sad (uabd (s.readVReg128 7) (s.mem.read128 src)) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    change (laneN ((s.mem.write128 ring (uabd (s.readVReg128 7) (s.mem.read128 src))).read128 sad) 16 i).toNat ≤ 1302
    rw [hm.1]; exact hl i hi
  · intro i hi
    change (laneN ((s.mem.write128 ring (uabd (s.readVReg128 7) (s.mem.read128 src))).read128 (sad+16#64)) 16 i).toNat ≤ 1302
    rw [hm.2]; exact hh i hi
  · intro i hi
    exact uabd_lanes _ _ hz hx i hi
  · exact hy

/-- The prefix must complete its four data accesses without a permission fault. -/
def PrefixPermissions (s : Arm64.State) (src old ring sad : BitVec 64) : Prop :=
  s.mem.canRead src 16 = true ∧ s.mem.canRead old 16 = true ∧ s.mem.canWrite ring 16 = true ∧
  let m := s.mem.write128 ring (uabd (s.readVReg128 7) (s.mem.read128 src))
  m.canRead sad 16 = true ∧ m.canRead (sad+16#64) 16 = true

open NoCompiler.ISA.AArch64

theorem ldr (s : Arm64.State) (r i v : BitVec 5) (hr : (r == 31#5) = false) (hi : (i == 31#5) = false) :
    exec (.ldrSimd .Q128 v (.RegOffset (.gpr r) (.gpr i) .UXTX 0)) s =
      if s.mem.canRead (s.regs.read r + s.regs.read i) 16 then
        (s.writeVReg128 v (s.mem.read128 (s.regs.read r + s.regs.read i))).advancePC
      else s.setStatus (.Exception "permission fault") := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr r) + (s.readReg64 (.gpr i) <<< 0)) 16) then
      s.setStatus (.Exception "permission fault") else
      (s.writeVReg128 v (s.mem.read128 (s.readReg64 (.gpr r) + (s.readReg64 (.gpr i) <<< 0)))).advancePC) = _
  simp only [BitVec.shiftLeft_zero, State.readReg64, hr, hi, Bool.false_eq_true, ite_false]
  cases h : s.mem.canRead (s.regs.read r + s.regs.read i) 16 <;> simp

theorem str (s : Arm64.State) (r i v : BitVec 5) (hr : (r == 31#5) = false) (hi : (i == 31#5) = false) :
    exec (.strSimd .Q128 v (.RegOffset (.gpr r) (.gpr i) .UXTX 0)) s =
      if s.mem.canWrite (s.regs.read r + s.regs.read i) 16 then
        (s.setMem (s.mem.write128 (s.regs.read r + s.regs.read i) (s.readVReg128 v))).advancePC
      else s.setStatus (.Exception "permission fault") := by
  change (if !(s.mem.canWrite (s.readReg64 (.gpr r) + (s.readReg64 (.gpr i) <<< 0)) 16) then
      s.setStatus (.Exception "permission fault") else
      (s.setMem (s.mem.write128 (s.readReg64 (.gpr r) + (s.readReg64 (.gpr i) <<< 0)) (s.readVReg128 v))).advancePC) = _
  simp only [BitVec.shiftLeft_zero, State.readReg64, hr, hi, Bool.false_eq_true, ite_false]
  cases h : s.mem.canWrite (s.regs.read r + s.regs.read i) 16 <;> simp

theorem ldp (s : Arm64.State) (r : BitVec 5) (hr : (r == 31#5) = false) :
    exec (.ldpSimd .Q128 18 19 (.Offset (.gpr r) (-16#64))) s =
      if s.mem.canRead (s.regs.read r + (-16#64)) 16 && s.mem.canRead (s.regs.read r + (-16#64) + 16) 16 then
        ((s.writeVReg128 18 (s.mem.read128 (s.regs.read r + (-16#64)))).writeVReg128 19
          (s.mem.read128 (s.regs.read r + (-16#64) + 16))).advancePC
      else s.setStatus (.Exception "permission fault") := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr r) + (-16#64)) 16 && s.mem.canRead (s.readReg64 (.gpr r) + (-16#64) + 16) 16) then
      s.setStatus (.Exception "permission fault") else
      ((s.writeVReg128 18 (s.mem.read128 (s.readReg64 (.gpr r) + (-16#64)))).writeVReg128 19
        (s.mem.read128 (s.readReg64 (.gpr r) + (-16#64) + 16))).advancePC) = _
  simp only [State.readReg64, hr, Bool.false_eq_true, ite_false]
  cases h : (s.mem.canRead (s.regs.read r + (-16#64)) 16 && s.mem.canRead (s.regs.read r + (-16#64) + 16) 16) <;> simp

def prefixA : List (BitVec 32) := [0x3ceb6810, 0x6e3074f0, 0x3ceb6951, 0x3cab6990, 0xad7fcc32]

theorem prefixA_actual (s : Arm64.State)
    (h : PrefixPermissions s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64))) :
    executeWords prefixA s = (prefixResult s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64))).setPC (s.pc + 20#64) := by
  obtain ⟨hsrc, hold, hring, hsad, hsad2⟩ := h
  simp only [prefixA, execute_cons]
  have load1 (t : Arm64.State) : executeWords [0x3ceb6810] t =
    exec (.ldrSimd .Q128 16 (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)) t := rfl
  have diff (t : Arm64.State) : executeWords [0x6e3074f0] t =
      (t.writeVReg128 16 (uabd (t.readVReg128 7) (t.readVReg128 16))).advancePC := by rfl
  have load2 (t : Arm64.State) : executeWords [0x3ceb6951] t =
    exec (.ldrSimd .Q128 17 (.RegOffset (.gpr 10) (.gpr 11) .UXTX 0)) t := rfl
  have store (t : Arm64.State) : executeWords [0x3cab6990] t =
    exec (.strSimd .Q128 16 (.RegOffset (.gpr 12) (.gpr 11) .UXTX 0)) t := rfl
  have pair (t : Arm64.State) : executeWords [0xad7fcc32] t =
    exec (.ldpSimd .Q128 18 19 (.Offset (.gpr 1) (-16#64))) t := rfl
  simp only [State.readVReg128, VRegFile.read, BitVec.add_assoc, show (-16#64 + 16#64) = 0#64 by decide, BitVec.add_zero] at hsad hsad2
  simp only [load1, diff, load2, store, pair,
    ldr _ 0 11 16 (by decide) (by decide), ldr _ 10 11 17 (by decide) (by decide),
    str _ 12 11 16 (by decide) (by decide), ldp _ 1 (by decide),
    State.writeVReg128, State.readVReg128, VRegFile.read, VRegFile.write,
    State.advancePC, State.setMem, State.setPC, prefixResult, hsrc, hold, hring, hsad,
    ite_true, show (16 : BitVec 5) ≠ 17 by decide, show (7 : BitVec 5) ≠ 16 by decide, ite_false,
    Bool.true_and]
  simp only [State.mk.injEq, true_and, and_true, BitVec.add_assoc, show (-16#64 + 16) = 0#64 by decide, BitVec.add_zero, hsad2, ite_true]
  refine ⟨?_, rfl⟩
  apply VRegFile.ext; funext i
  by_cases hi : i = 16 <;> simp only [hi, ite_true, ite_false, show (-16#64 + 16#64) = 0#64 by decide, BitVec.add_zero]

def prefixB : List (BitVec 32) := [0x3cef6b90, 0x6e3074f0, 0x3cef6911, 0x3caf6870, 0xad7fccb2]

theorem prefixB_actual (s : Arm64.State)
    (h : PrefixPermissions s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64))) :
    executeWords prefixB s = (prefixResult s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64))).setPC (s.pc + 20#64) := by
  obtain ⟨hsrc, hold, hring, hsad, hsad2⟩ := h
  simp only [prefixB, execute_cons]
  have load1 (t : Arm64.State) : executeWords [0x3cef6b90] t =
    exec (.ldrSimd .Q128 16 (.RegOffset (.gpr 28) (.gpr 15) .UXTX 0)) t := rfl
  have diff (t : Arm64.State) : executeWords [0x6e3074f0] t =
      (t.writeVReg128 16 (uabd (t.readVReg128 7) (t.readVReg128 16))).advancePC := by rfl
  have load2 (t : Arm64.State) : executeWords [0x3cef6911] t =
    exec (.ldrSimd .Q128 17 (.RegOffset (.gpr 8) (.gpr 15) .UXTX 0)) t := rfl
  have store (t : Arm64.State) : executeWords [0x3caf6870] t =
    exec (.strSimd .Q128 16 (.RegOffset (.gpr 3) (.gpr 15) .UXTX 0)) t := rfl
  have pair (t : Arm64.State) : executeWords [0xad7fccb2] t =
    exec (.ldpSimd .Q128 18 19 (.Offset (.gpr 5) (-16#64))) t := rfl
  simp only [State.readVReg128, VRegFile.read, BitVec.add_assoc, show (-16#64 + 16#64) = 0#64 by decide, BitVec.add_zero] at hsad hsad2
  simp only [load1, diff, load2, store, pair,
    ldr _ 28 15 16 (by decide) (by decide), ldr _ 8 15 17 (by decide) (by decide),
    str _ 3 15 16 (by decide) (by decide), ldp _ 5 (by decide),
    State.writeVReg128, State.readVReg128, VRegFile.read, VRegFile.write,
    State.advancePC, State.setMem, State.setPC, prefixResult, hsrc, hold, hring, hsad,
    ite_true, show (16 : BitVec 5) ≠ 17 by decide, show (7 : BitVec 5) ≠ 16 by decide, ite_false,
    Bool.true_and]
  simp only [State.mk.injEq, true_and, and_true, BitVec.add_assoc, show (-16#64 + 16) = 0#64 by decide, BitVec.add_zero, hsad2, ite_true]
  refine ⟨?_, rfl⟩
  apply VRegFile.ext; funext i
  by_cases hi : i = 16 <;> simp only [hi, ite_true, ite_false, show (-16#64 + 16#64) = 0#64 by decide, BitVec.add_zero]

end StereoApprox

#print axioms StereoApprox.prefixA_actual
#print axioms StereoApprox.prefixB_actual
#print axioms StereoApprox.prefix_ranges
