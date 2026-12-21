import CanonicalCallerWVectorLoop
import CanonicalCallerXVectorSetup

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem w_vector_setup_load (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 112#64)=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true) :
    execWords [0xa9472beb] s =
      ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
        (.gpr 10) (s.mem.read64 (s.sp+120#64))).advancePC := by
  change execLdp .W64 false (.gpr 11) (.gpr 10) (.Offset .sp 112#64) s = _
  unfold execLdp
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _) = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega,h0,h1]
  simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
    (.gpr 10) (s.mem.read64 (s.sp+112#64+8#64))).advancePC = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega]

theorem w_vector_setup_geometry (s : Arm64.State) :
    let t := execWords [0x9b1c296b,0x927d6d2a,0x9100216b] s
    t.regs.read 11=s.regs.read 10+s.regs.read 11*s.regs.read 28+8#64 ∧
    t.regs.read 10=s.regs.read 9 &&& 0x7ffffff8#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧ t.pc=s.pc+12#64 ∧
    (∀ r : BitVec 5, r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
  · change (AddWithCarry64 (s.regs.read 10+s.regs.read 11*s.regs.read 28) 8#64 false).1=_
    have H (v : BitVec 64) : (AddWithCarry64 v 8#64 false).1=v+8#64 := by
      change ((0#65+((8#64).zeroExtend 65+v.zeroExtend 65)).truncate 64)=_
      bv_decide
    rw [H]
  · change s.pc+4#64+4#64+4#64=_
    bv_omega
  · intro r h10 h11
    change (if r=11 then _ else if r=10 then _ else if r=11 then _ else s.regs.read r)=_
    rw [ite_eq_right h11,ite_eq_right h10,ite_eq_right h11]

theorem w_vector_setup_minimum (s : Arm64.State) (i : Nat) (hi : i<2) :
    lane64 ((execWords [0x4e080401] s).readVReg128 1) i=s.readVReg64 0 := by
  change lane64 (mapSimdLanes true 64 0#128 (fun _ => getSimdLane (s.readVReg128 0) 64 0)) i=_
  unfold lane64
  rw [getSimdLane_trunc64 (by decide),laneN_map (by decide),ite_eq_left (show i<(if true then 128 else 64)/64 from hi)]
  have H (v : BitVec 128) : BitVec.ofNat 64 ((getSimdLane v 64 0).toNat % 2^64)=v.truncate 64 := by
    have E : getSimdLane v 64 0=(v.truncate 64).zeroExtend 128 := by unfold getSimdLane; bv_decide
    rw [E,ofNat_zext64]
  exact H _

#print axioms w_vector_setup_load
#print axioms w_vector_setup_geometry
#print axioms w_vector_setup_minimum

theorem w_vector_setup_output (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 72#64)=true)
    (hr : s.mem.canRead (s.sp+72#64) 8=true) :
    execWords [0xf94027ec] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (s.sp+72#64))).advancePC := by
  change execLdr .W64 .X64 false (.gpr 12) (.Offset .sp 72#64) s=_
  unfold execLdr
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.sp+72#64) 8) then _ else _) = _
  rw [hr]
  rfl

theorem w_vector_setup_copy_count (s : Arm64.State) :
    execWords [0xaa0a03ed] s=(s.writeReg64 (.gpr 13) (s.regs.read 10)).advancePC := by
  change (s.writeReg64 (.gpr 13) (0#64 ||| shiftVal .W64 (s.regs.read 10) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

theorem w_vector_setup_constants (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 32#64)=true)
    (h0 : s.mem.canRead (s.sp+32#64) 16=true)
    (h1 : s.mem.canRead (s.sp+48#64) 16=true) :
    execWords [0xad414bf3] s=
      ((s.writeVReg128 19 (s.mem.read128 (s.sp+32#64))).writeVReg128 18
        (s.mem.read128 (s.sp+48#64))).advancePC := by
  change (if !checkAddrSPAligned s (.Offset .sp 32#64) then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+32#64) 16 && s.mem.canRead (s.sp+32#64+16#64) 16) then
    s.setStatus (.Exception "permission fault") else
    ((s.writeVReg128 19 (s.mem.read128 (s.sp+32#64))).writeVReg128 18 (s.mem.read128 (s.sp+32#64+16#64))).advancePC) = _
  simp only [ha,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [BitVec.add_assoc]
  change (if !(s.mem.canRead (s.sp+32#64) 16 && s.mem.canRead (s.sp+48#64) 16) then _ else _) = _
  simp only [h0,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

#print axioms w_vector_setup_output
#print axioms w_vector_setup_copy_count
#print axioms w_vector_setup_constants

end StereoApprox.Canonical
