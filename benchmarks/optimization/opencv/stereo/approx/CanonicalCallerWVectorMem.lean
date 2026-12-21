import CanonicalCallerWLoop
import NoCompiler.ISA.AArch64.Rel.VecMem

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem w_vector_load (s : Arm64.State)
    (h0 : s.mem.canRead (s.regs.read 11-8#64) 8=true)
    (h1 : s.mem.canRead (s.regs.read 11) 8=true) :
    execWords [0x6d7f8d62] s =
      ((s.writeVReg64 2 (s.mem.read64 (s.regs.read 11-8#64))).writeVReg64
        3 (s.mem.read64 (s.regs.read 11))).advancePC := by
  have H0 : s.mem.canRead (s.regs.read 11+(-8#64)) 8=true := by
    rw [show ∀ a : BitVec 64, a+(-8#64)=a-8#64 by intro a; bv_omega]; exact h0
  have H1 : s.mem.canRead (s.regs.read 11+(-8#64)+8#64) 8=true := by
    rw [show ∀ a : BitVec 64, a+(-8#64)+8#64=a by intro a; bv_omega]; exact h1
  change (if !(s.mem.canRead (s.regs.read 11+(-8#64)) 8 &&
        s.mem.canRead (s.regs.read 11+(-8#64)+8#64) 8) then _ else _) = _
  simp only [H0,H1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((s.writeVReg64 2 (s.mem.read64 (s.regs.read 11+(-8#64)))).writeVReg64
    3 (s.mem.read64 (s.regs.read 11+(-8#64)+8#64))).advancePC = _
  rw [show ∀ a : BitVec 64, a+(-8#64)+8#64=a by intro a; bv_omega,
    show ∀ a : BitVec 64, a+(-8#64)=a-8#64 by intro a; bv_omega]

theorem w_vector_store (s : Arm64.State)
    (h0 : s.mem.canWrite (s.regs.read 12-16#64) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 12) 16=true) :
    execWords [0xad3f8d82] s =
      (s.setMem ((s.mem.write128 (s.regs.read 12-16#64) (s.readVReg128 2)).write128
        (s.regs.read 12) (s.readVReg128 3))).advancePC := by
  have H0 : s.mem.canWrite (s.regs.read 12+(-16#64)) 16=true := by
    rw [show ∀ a : BitVec 64, a+(-16#64)=a-16#64 by intro a; bv_omega]; exact h0
  have H1 : s.mem.canWrite (s.regs.read 12+(-16#64)+16#64) 16=true := by
    rw [show ∀ a : BitVec 64, a+(-16#64)+16#64=a by intro a; bv_omega]; exact h1
  change (if !(s.mem.canWrite (s.regs.read 12+(-16#64)) 16 &&
        s.mem.canWrite (s.regs.read 12+(-16#64)+16#64) 16) then _ else _) = _
  simp only [H0,H1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change (s.setMem ((s.mem.write128 (s.regs.read 12+(-16#64)) (s.readVReg128 2)).write128
    (s.regs.read 12+(-16#64)+16#64) (s.readVReg128 3))).advancePC = _
  rw [show ∀ a : BitVec 64, a+(-16#64)+16#64=a by intro a; bv_omega,
    show ∀ a : BitVec 64, a+(-16#64)=a-16#64 by intro a; bv_omega]

#print axioms w_vector_load
#print axioms w_vector_store
theorem w_vector_load_lane (s : Arm64.State)
    (h0 : s.mem.canRead (s.regs.read 11-8#64) 8=true)
    (h1 : s.mem.canRead (s.regs.read 11) 8=true)
    (j : Nat) (hj : j<4) :
    (getSimdLane ((execWords [0x6d7f8d62] s).readVReg128 2) 16 j).truncate 16 =
      s.mem.read16 (s.regs.read 11-8#64+BitVec.ofNat 64 (2*j)) ∧
    (getSimdLane ((execWords [0x6d7f8d62] s).readVReg128 3) 16 j).truncate 16 =
      s.mem.read16 (s.regs.read 11+BitVec.ofNat 64 (2*j)) := by
  rw [w_vector_load s h0 h1]
  have H (m : Memory) (a : BitVec 64) (k : Nat) (hk : k<4) :
      (getSimdLane ((m.read64 a).zeroExtend 128) 16 k).truncate 16 =
        m.read16 (a+BitVec.ofNat 64 (2*k)) := by
    have K : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases K with rfl|rfl|rfl|rfl <;>
      unfold Memory.read64 Memory.read16 getSimdLane <;>
      simp only [Nat.reduceMul,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    all_goals
      try rw [show ∀ a : BitVec 64, a+2#64+1#64=a+3#64 by intro a; bv_omega]
      try rw [show ∀ a : BitVec 64, a+4#64+1#64=a+5#64 by intro a; bv_omega]
      try rw [show ∀ a : BitVec 64, a+6#64+1#64=a+7#64 by intro a; bv_omega]
      bv_decide
  exact ⟨H _ _ j hj,H _ _ j hj⟩

#print axioms w_vector_load_lane

end StereoApprox.Canonical
