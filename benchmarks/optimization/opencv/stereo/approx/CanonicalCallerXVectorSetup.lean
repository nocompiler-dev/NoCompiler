import CanonicalCallerXVectorLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem x_setup_mask (s : Arm64.State) :
    (execWords [0x927d6e88] s).regs.read 8 = s.regs.read 20 &&& 0x7ffffff8#64 := rfl

theorem x_setup_count_exact : ∀ w : Fin 2593,
    BitVec.ofNat 64 w.val &&& 0x7ffffff8#64 = BitVec.ofNat 64 (8*(w.val/8)) := by native_decide

theorem x_setup_adrp (s : Arm64.State) (hp : s.pc=0x1028a3c) :
    (execWords [0xd0fffec9] s).regs.read 9=0x1002000 := by
  change (s.pc &&& 0xfffffffffffff000#64)+(-0x26000#64)=_
  rw [hp]; decide

theorem x_setup_constant (s : Arm64.State)
    (h9 : s.regs.read 9=0x1002000)
    (hr : s.mem.canRead 0x1002530 16=true)
    (hv : s.mem.read128 0x1002530=0x00000003000000020000000100000000#128) :
    execWords [0x3dc14d22] s=(s.writeVReg128 2 0x00000003000000020000000100000000#128).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 9+1328#64) 16) then _ else _) = _
  have H : s.mem.canRead (s.regs.read 9+1328#64) 16=true := by
    rw [h9]; exact hr
  rw [H]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (s.writeVReg128 2 (s.mem.read128 (s.regs.read 9+1328#64))).advancePC=_
  rw [h9]
  change (s.writeVReg128 2 (s.mem.read128 0x1002530)).advancePC=_
  rw [hv]

theorem x_setup_constants (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4f000483] s).readVReg128 3) i=4#32 ∧
    lane32 ((execWords [0x4f000504] s).readVReg128 4) i=8#32 := by
  have J : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  change lane32 0x00000004000000040000000400000004#128 i=4#32 ∧
    lane32 0x00000008000000080000000800000008#128 i=8#32
  rcases J with rfl|rfl|rfl|rfl <;> decide

#print axioms x_setup_mask
#print axioms x_setup_count_exact
#print axioms x_setup_adrp
#print axioms x_setup_constant
#print axioms x_setup_constants

theorem x_setup_center (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4e040401] s).readVReg128 1) i=s.readVReg32 0 := by
  change lane32 (mapSimdLanes true 32 0#128 (fun _ => getSimdLane (s.readVReg128 0) 32 0)) i=_
  unfold lane32
  rw [getSimdLane_trunc32,laneN_map (by decide),ite_eq_left (show i<(if true then 128 else 64)/32 from hi)]
  have H (v : BitVec 128) : (BitVec.ofNat 64 ((getSimdLane v 32 0).toNat % 2^32)).truncate 32=v.truncate 32 := by
    have E : getSimdLane v 32 0=(v.truncate 32).zeroExtend 128 := by
      unfold getSimdLane
      bv_decide
    rw [E]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  exact H _

#print axioms x_setup_center

end StereoApprox.Canonical
