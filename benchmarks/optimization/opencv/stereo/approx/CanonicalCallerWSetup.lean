import CanonicalCallerELF
import RowBody

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem setup_load (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 112#64)=true)
    (h0 : s.mem.canRead (s.readReg64 .sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.readReg64 .sp+120#64) 8=true) :
    execWords [0xa94733eb] s =
      ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.readReg64 .sp+112#64))).writeReg64
        (.gpr 12) (s.mem.read64 (s.readReg64 .sp+120#64))).advancePC := by
  change execLdp .W64 false (.gpr 11) (.gpr 12) (.Offset .sp 112#64) s = _
  unfold execLdp
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.readReg64 .sp+112#64) 8 &&
      s.mem.canRead (s.readReg64 .sp+112#64+8#64) 8) then _ else _) = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega,h0,h1]
  simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.readReg64 .sp+112#64))).writeReg64
    (.gpr 12) (s.mem.read64 (s.readReg64 .sp+112#64+8#64))).advancePC = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega]

private theorem add64 (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
  change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
  bv_decide

private theorem sub64_setup (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1=a-b := by
  change ((1#65+((~~~b).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
  bv_decide

private theorem setup_arithmetic (s : Arm64.State) :
    let t := execWords (callerScalarSetupWords.drop 1) s
    t.regs.read 11=s.regs.read 12+s.regs.read 11*s.regs.read 28+(s.regs.read 10 <<< 1) ∧
    t.regs.read 12=s.regs.read 23+(s.regs.read 10 <<< 2) ∧
    t.regs.read 9=s.regs.read 9-s.regs.read 10 ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r ≠ 9 → r ≠ 11 → r ≠ 12 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=s.pc+36#64 := by
  dsimp only
  refine ⟨?_,?_,?_,rfl,rfl,?_,fun _ => rfl,?_⟩
  · change (AddWithCarry64 (s.regs.read 12)
      ((AddWithCarry64 (0#64+s.regs.read 11*s.regs.read 28) (s.regs.read 10 <<< 1) false).1 <<< 0) false).1 = _
    rw [BitVec.shiftLeft_zero,BitVec.zero_add,add64,add64]
    bv_omega
  · change (AddWithCarry64 (s.regs.read 23) (s.regs.read 10 <<< 2) false).1 = _
    exact add64 _ _
  · change (AddWithCarry64 (s.regs.read 9) (~~~(s.regs.read 10 <<< 0)) true).1 = _
    rw [BitVec.shiftLeft_zero,sub64_setup]
  · intro r h9 h11 h12
    change (if r=9 then _ else if r=12 then _ else if r=11 then _ else if r=11 then _ else if r=11 then _ else s.regs.read r)=_
    rw [ite_eq_right h9,ite_eq_right h12,ite_eq_right h11,ite_eq_right h11,ite_eq_right h11]
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega

#print axioms setup_arithmetic
/-- Actual scalar-tail setup after the vector denominator phase. -/
theorem caller_w_setup (s : Arm64.State) (pc : s.pc=0x1028c78)
    (ha : checkAddrSPAligned s (.Offset .sp 112#64)=true)
    (h0 : s.mem.canRead (s.readReg64 .sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.readReg64 .sp+120#64) 8=true) :
    let t := execWords callerScalarSetupWords s
    t.regs.read 11=s.mem.read64 (s.readReg64 .sp+120#64)+
      s.mem.read64 (s.readReg64 .sp+112#64)*s.regs.read 28+(s.regs.read 10 <<< 1) ∧
    t.regs.read 12=s.regs.read 23+(s.regs.read 10 <<< 2) ∧
    t.regs.read 9=s.regs.read 9-s.regs.read 10 ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r ≠ 9 → r ≠ 11 → r ≠ 12 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=0x1028ca0 := by
  let a := ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.readReg64 .sp+112#64))).writeReg64
        (.gpr 12) (s.mem.read64 (s.readReg64 .sp+120#64))).advancePC
  have E : execWords callerScalarSetupWords s = execWords (callerScalarSetupWords.drop 1) a := by
    rw [show callerScalarSetupWords = [0xa94733eb] ++ callerScalarSetupWords.drop 1 by decide]
    -- Use a fixed list to avoid rewriting the occurrence under drop.
    change execWords [0xa94733eb,0x9b1c7d6b,0x8b0a056b,0x8b0b018b,0x8b0a0aec,0xcb0a0129,0xd503201f,0xd503201f,0xd503201f,0xd503201f] s = _
    rw [exec_cons,setup_load s ha h0 h1]
    rfl
  have F := setup_arithmetic a
  dsimp only
  rw [E]
  refine ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2.1,?_,F.2.2.2.2.2.2.1,?_⟩
  · intro r h9 h11 h12
    rw [F.2.2.2.2.2.1 r h9 h11 h12]
    change (if r=12 then _ else if r=11 then _ else s.regs.read r)=_
    rw [ite_eq_right h12,ite_eq_right h11]
  · rw [F.2.2.2.2.2.2.2]
    change s.pc+4#64+36#64=_
    rw [pc]; decide

#print axioms caller_w_setup

end StereoApprox.Canonical
