import RowScalar
import NoCompiler.ISA.AArch64.Lowering.Pair
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound

namespace StereoApprox.Row
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def scalar64Store : List (BitVec 32) := [0xfc1f8164, 0xbc00c563]
def scalar32Store : List (BitVec 32) := [0x2d3f1564, 0xbc00c563]

theorem store64_first (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 11 + (-8#64)) 8 = true) :
    execWords [0xfc1f8164] s = (s.setMem (s.mem.write64 (s.regs.read 11 + (-8#64)) (s.readVReg64 4))).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 11 + (-8#64)) 8) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write64 (s.regs.read 11 + (-8#64)) (s.readVReg64 4))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]

theorem store64_first_frame (s : Arm64.State)
    (h : s.mem.canWrite (s.regs.read 11+(-8#64)) 8=true) :
    let t := execWords [0xfc1f8164] s
    t.mem=s.mem.write64 (s.regs.read 11+(-8#64)) (s.readVReg64 4) ∧
    t.pc=s.pc+4#64 ∧ t.status=s.status := by
  rw [store64_first s h]
  exact ⟨rfl,rfl,rfl⟩

theorem store64_first_other (s : Arm64.State) (p : Word)
    (h : 8 ≤ (p-(s.regs.read 11+(-8#64))).toNat) :
    (s.mem.write64 (s.regs.read 11+(-8#64)) (s.readVReg64 4)).read8 p=s.mem.read8 p := by
  have H := congrFun (view_write64 s.mem (s.regs.read 11+(-8#64)) (s.readVReg64 4)) p
  change (s.mem.write64 _ _).read8 p=_ at H
  rw [H,Machine.Bytes.writeLE_apply _ _ _ (by decide),ite_eq_right (by omega)]
  rfl

private theorem store32_first (s : Arm64.State)
    (h0 : s.mem.canWrite (s.regs.read 11 + (-8#64)) 4 = true)
    (h1 : s.mem.canWrite (s.regs.read 11 + (-8#64) + 4#64) 4 = true) :
    execWords [0x2d3f1564] s = (s.setMem ((s.mem.write32 (s.regs.read 11 + (-8#64)) (s.readVReg32 4)).write32
      (s.regs.read 11 + (-8#64) + 4#64) (s.readVReg32 5))).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 11 + (-8#64)) 4 && s.mem.canWrite (s.regs.read 11 + (-8#64) + 4#64) 4) then
      s.setStatus (.Exception "permission fault") else
      (s.setMem ((s.mem.write32 (s.regs.read 11 + (-8#64)) (s.readVReg32 4)).write32
      (s.regs.read 11 + (-8#64) + 4#64) (s.readVReg32 5))).advancePC) = _
  simp only [h0,h1,Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]

private theorem store_last (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 11) 4 = true) :
    execWords [0xbc00c563] s = ((s.setMem (s.mem.write32 (s.regs.read 11) (s.readVReg32 3))).writeReg64
      (.gpr 11) (s.regs.read 11 + 12#64)).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 11) 4) then s.setStatus (.Exception "permission fault") else
      ((s.setMem (s.mem.write32 (s.regs.read 11) (s.readVReg32 3))).writeReg64 (.gpr 11) (s.regs.read 11 + 12#64)).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]

def stored64 (s : Arm64.State) : Arm64.Memory :=
  (s.mem.write64 (s.regs.read 11 + (-8#64)) (s.readVReg64 4)).write32 (s.regs.read 11) (s.readVReg32 3)

def stored32 (s : Arm64.State) : Arm64.Memory :=
  ((s.mem.write32 (s.regs.read 11+(-8#64)) (s.readVReg32 4)).write32 (s.regs.read 11+(-8#64)+4#64)
    (s.readVReg32 5)).write32 (s.regs.read 11) (s.readVReg32 3)

theorem scalar64_store_effect (s : Arm64.State) (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    execWords scalar64Store s = ((s.setMem (stored64 s)).writeReg64 (.gpr 11) (s.regs.read 11+12#64)).setPC (s.pc+8#64) := by
  unfold scalar64Store
  rw [exec_cons, store64_first s h0, store_last]
  · simp only [stored64, State.setMem, State.setPC, State.advancePC, State.writeReg64, State.readVReg32, State.readVReg128, State.mk.injEq, true_and, and_true, BitVec.add_assoc]; rfl
  · change (s.mem.writeSized .X64 (s.regs.read 11+(-8#64)) (s.readVReg64 4)).canWrite (s.regs.read 11) 4 = true
    rw [NoCompiler.ISA.AArch64.Lowering.canWrite_after_store]; exact h1

theorem scalar32_store_effect (s : Arm64.State)
    (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 4 = true)
    (h1 : s.mem.canWrite (s.regs.read 11+(-8#64)+4#64) 4 = true)
    (h2 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    execWords scalar32Store s = ((s.setMem (stored32 s)).writeReg64 (.gpr 11) (s.regs.read 11+12#64)).setPC (s.pc+8#64) := by
  unfold scalar32Store
  rw [exec_cons, store32_first s h0 h1, store_last]
  · simp only [stored32, State.setMem, State.setPC, State.advancePC, State.writeReg64, State.readVReg32, State.readVReg128, State.mk.injEq, true_and, and_true, BitVec.add_assoc]; rfl
  · change ((s.mem.write32 (s.regs.read 11+(-8#64)) (s.readVReg32 4)).write32
      (s.regs.read 11+(-8#64)+4#64) (s.readVReg32 5)).canWrite (s.regs.read 11) 4 = true
    have h32 (m : Arm64.Memory) (a p : Word) (v : BitVec 32) : (m.write32 a v).canWrite p 4 = m.canWrite p 4 := by
      simpa [Memory.writeSized] using NoCompiler.ISA.AArch64.Lowering.canWrite_after_store m .W32 a (v.zeroExtend 64) p 4
    rw [h32, h32]; exact h2

private theorem outside_width (a : Word) (i j w : Nat) (hi : i < 12) (hj : j < 12) (hw : w ≤ 8)
    (h : i < j ∨ j+w ≤ i) : w ≤ (a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 j)).toNat := by
  have he : a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 j) = BitVec.ofNat 64 i - BitVec.ofNat 64 j := by bv_omega
  rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem addr8 (a : Word) : a + (-8#64) + 8#64 = a := by bv_omega
private theorem addr_add (a : Word) (n i : Nat) : a + BitVec.ofNat 64 n + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (n+i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem word_from_64 (v : BitVec 128) (j : Nat) (hj : j < 2) :
    (v.truncate 64).toNat / 256^(4*j) % 256^4 = (lane32 v j).toNat := by
  rw [lane32_toNat, BitVec.toNat_setWidth]
  have hc : j = 0 ∨ j = 1 := by omega
  rcases hc with rfl | rfl <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.pow_zero, Nat.div_one] <;> omega

private theorem view32 (m : Arm64.Memory) (a : Word) (v : BitVec 32) :
    view (m.write32 a v) = writeLE (view m) a v.toNat 4 := by
  have h := view_writeSized m .W32 a (v.zeroExtend 64)
  have hv : (v.zeroExtend 64).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  rw [hv] at h
  change view (m.write32 a ((v.zeroExtend 64).truncate 32)) = _ at h
  rw [show (v.zeroExtend 64).truncate 32 = v by simp] at h
  exact h

private theorem read64pair (M : NoCompiler.Rel.Mem) (a : Word) (v : BitVec 64) (z : BitVec 32)
    (j : Nat) (hj : j < 2) :
    readLE (writeLE (writeLE M a v.toNat 8) (a+8#64) z.toNat 4)
      (a+BitVec.ofNat 64 (4*j)) 4 = v.toNat / 256^(4*j) % 256^4 := by
  rw [NoCompiler.Rel.readLE_writeLE_out]
  · exact NoCompiler.Rel.readLE_writeLE_in M a v.toNat (by omega) (by decide)
  · intro i hi; rw [addr_add]; exact outside_width _ _ 8 4 (by omega) (by decide) (by decide) (by omega)

private theorem read_last (M : NoCompiler.Rel.Mem) (a : Word) (z : BitVec 32) :
    readLE (writeLE M a z.toNat 4) a 4 = z.toNat := by
  have h := NoCompiler.Rel.readLE_writeLE_in M a z.toNat (w:=4) (k:=0) (n:=4) (by decide) (by decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt z.isLt] using h

/-- Scalar FP64 stores the two narrowed packed lanes, then the scalar Z. -/
theorem read_stored64 (s : Arm64.State) (c : Nat) (hc : c < 3) :
    (stored64 s).read32 (s.regs.read 11 + (-8#64) + BitVec.ofNat 64 (4*c)) =
      if c = 2 then s.readVReg32 3 else lane32 (s.readVReg128 4) c := by
  apply BitVec.eq_of_toNat_eq
  unfold stored64
  rw [← readLE_view4, view32, view_write64]
  let a := s.regs.read 11 + (-8#64)
  change readLE (writeLE (writeLE (view s.mem) a (s.readVReg64 4).toNat 8) (s.regs.read 11) (s.readVReg32 3).toNat 4)
    (a + BitVec.ofNat 64 (4*c)) 4 = _
  have haddr : s.regs.read 11 = a+8#64 := (addr8 _).symm
  rw [haddr]
  by_cases h2 : c = 2
  · subst c
    change readLE (writeLE (writeLE (view s.mem) a (s.readVReg64 4).toNat 8) (a+8#64) (s.readVReg32 3).toNat 4) (a+8#64) 4 = _
    rw [read_last]; rfl
  · have hj : c < 2 := by omega
    rw [ite_eq_right h2, read64pair _ _ _ _ c hj]
    exact word_from_64 _ c hj

private theorem read_three (M : NoCompiler.Rel.Mem) (a : Word) (x y z : BitVec 32) (c : Nat) (hc : c < 3) :
    readLE (writeLE (writeLE (writeLE M a x.toNat 4) (a+4#64) y.toNat 4) (a+8#64) z.toNat 4)
      (a + BitVec.ofNat 64 (4*c)) 4 = (if c = 0 then x else if c = 1 then y else z).toNat := by
  have hcase : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero, ite_true]
    change readLE (writeLE (writeLE (writeLE M a x.toNat 4) (a+4#64) y.toNat 4) (a+8#64) z.toNat 4) a 4 = x.toNat
    rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [NoCompiler.Rel.readLE_writeLE_out]
      · exact read_last M a x
      · intro i hi; exact outside_width a i 4 4 (by omega) (by decide) (by decide) (by omega)
    · intro i hi; exact outside_width a i 8 4 (by omega) (by decide) (by decide) (by omega)
  · change readLE (writeLE (writeLE (writeLE M a x.toNat 4) (a+4#64) y.toNat 4) (a+8#64) z.toNat 4) (a+4#64) 4 = y.toNat
    rw [NoCompiler.Rel.readLE_writeLE_out]
    · exact read_last _ _ y
    · intro i hi; rw [addr_add]; exact outside_width _ _ 8 4 (by omega) (by decide) (by decide) (by omega)
  · change readLE (writeLE (writeLE (writeLE M a x.toNat 4) (a+4#64) y.toNat 4) (a+8#64) z.toNat 4) (a+8#64) 4 = z.toNat
    exact read_last _ _ z

/-- Scalar FP32 stores X/Y as a pair of scalar words, then Z. -/
theorem read_stored32 (s : Arm64.State) (c : Nat) (hc : c < 3) :
    (stored32 s).read32 (s.regs.read 11 + (-8#64) + BitVec.ofNat 64 (4*c)) =
      if c = 0 then s.readVReg32 4 else if c = 1 then s.readVReg32 5 else s.readVReg32 3 := by
  apply BitVec.eq_of_toNat_eq
  unfold stored32
  rw [← readLE_view4, view32, view32, view32]
  let a := s.regs.read 11 + (-8#64)
  change readLE (writeLE (writeLE (writeLE (view s.mem) a (s.readVReg32 4).toNat 4) (a+4#64) (s.readVReg32 5).toNat 4)
    (s.regs.read 11) (s.readVReg32 3).toNat 4) (a+BitVec.ofNat 64 (4*c)) 4 = _
  have ha : s.regs.read 11 = a+8#64 := (addr8 _).symm
  rw [ha]
  exact read_three _ _ _ _ _ c hc

private theorem outside_scalar (a p : Word) (off : Nat) (h : 12 ≤ (p-a).toNat) (ho : off ≤ 8) :
    4 ≤ (p - (a + BitVec.ofNat 64 off)).toNat := by
  have he : p - (a + BitVec.ofNat 64 off) = (p-a) - BitVec.ofNat 64 off := by bv_omega
  rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (p-a).isLt; omega

theorem scalar64_other_byte (s : Arm64.State) (p : Word)
    (h : 12 ≤ (p - (s.regs.read 11+(-8#64))).toNat) : (stored64 s).read8 p = s.mem.read8 p := by
  have hmem : view (stored64 s) = writeLE (writeLE (view s.mem) (s.regs.read 11+(-8#64)) (s.readVReg64 4).toNat 8)
      (s.regs.read 11) (s.readVReg32 3).toNat 4 := by unfold stored64; rw [view32, view_write64]
  have H := congrFun hmem p
  change (stored64 s).read8 p = _ at H
  rw [H, Machine.Bytes.writeLE_apply _ _ _ (by decide)]
  have ho : 4 ≤ (p-s.regs.read 11).toNat := by
    have hh := outside_scalar (s.regs.read 11+(-8#64)) p 8 h (by decide)
    change 4 ≤ (p-(s.regs.read 11+(-8#64)+8#64)).toNat at hh
    rw [addr8] at hh; exact hh
  rw [ite_eq_right (by omega), Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right (by omega)]
  rfl

theorem scalar32_other_byte (s : Arm64.State) (p : Word)
    (h : 12 ≤ (p - (s.regs.read 11+(-8#64))).toNat) : (stored32 s).read8 p = s.mem.read8 p := by
  have hmem : view (stored32 s) = writeLE (writeLE (writeLE (view s.mem) (s.regs.read 11+(-8#64)) (s.readVReg32 4).toNat 4)
      (s.regs.read 11+(-8#64)+4#64) (s.readVReg32 5).toNat 4) (s.regs.read 11) (s.readVReg32 3).toNat 4 := by
    unfold stored32; rw [view32, view32, view32]
  have H := congrFun hmem p
  change (stored32 s).read8 p = _ at H
  rw [H, Machine.Bytes.writeLE_apply _ _ _ (by decide)]
  have ho : 4 ≤ (p-s.regs.read 11).toNat := by
    have hh := outside_scalar (s.regs.read 11+(-8#64)) p 8 h (by decide)
    change 4 ≤ (p-(s.regs.read 11+(-8#64)+8#64)).toNat at hh
    rw [addr8] at hh; exact hh
  have hm := outside_scalar (s.regs.read 11+(-8#64)) p 4 h (by decide)
  rw [ite_eq_right (by omega), Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right (by omega),
    Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right (by omega)]
  rfl

end StereoApprox.Row

