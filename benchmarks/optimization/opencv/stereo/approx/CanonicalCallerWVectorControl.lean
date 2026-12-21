import CanonicalCallerWVectorMem
import CanonicalCallerW

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def wVectorAdvanceWords := callerVectorGuardWords.drop 32

private theorem w_vector_sub (s : Arm64.State) :
    execWords [0xf10021ad] s =
      ((s.writeReg64 (.gpr 13) (s.regs.read 13-8#64)).setPState
        (AddWithCarry64 (s.regs.read 13) (~~~8#64) true).2).advancePC := by
  change ((s.writeReg64 (.gpr 13) (AddWithCarry64 (s.regs.read 13) (~~~8#64) true).1).setPState
    (AddWithCarry64 (s.regs.read 13) (~~~8#64) true).2).advancePC = _
  have H (a : BitVec 64) : (AddWithCarry64 a (~~~8#64) true).1=a-8#64 := by
    change ((1#65+((~~~8#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

private theorem w_vector_add (s : Arm64.State) :
    execWords [0x9100818c,0x9100416b] s =
      (((s.writeReg64 (.gpr 12) (s.regs.read 12+32#64)).advancePC).writeReg64
        (.gpr 11) (s.regs.read 11+16#64)).advancePC := by
  have H (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
    change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  change (((s.writeReg64 (.gpr 12) (AddWithCarry64 (s.regs.read 12) 32#64 false).1).advancePC).writeReg64
    (.gpr 11) (AddWithCarry64 (s.regs.read 11) 16#64 false).1).advancePC=_
  rw [H,H]

theorem w_vector_advance (s : Arm64.State) (hp : s.pc=0x1028c60) :
    let t := execWords wVectorAdvanceWords s
    t.regs.read 13=s.regs.read 13-8#64 ∧
    t.regs.read 12=s.regs.read 12+32#64 ∧ t.regs.read 11=s.regs.read 11+16#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 13=8 then 0x1028c70 else 0x1028be0) := by
  let a := ((s.writeReg64 (.gpr 13) (s.regs.read 13-8#64)).setPState
        (AddWithCarry64 (s.regs.read 13) (~~~8#64) true).2).advancePC
  let b := (((a.writeReg64 (.gpr 12) (a.regs.read 12+32#64)).advancePC).writeReg64
        (.gpr 11) (a.regs.read 11+16#64)).advancePC
  have E : execWords wVectorAdvanceWords s = execWords [0x54fffba1] b := by
    rw [show wVectorAdvanceWords=[0xf10021ad,0x9100818c,0x9100416b,0x54fffba1] by decide,exec_cons,w_vector_sub]
    change execWords ([0x9100818c,0x9100416b]++[0x54fffba1]) a = _
    unfold execWords
    rw [List.foldl_append]
    change execWords [0x54fffba1] (execWords [0x9100818c,0x9100416b] a)=_
    rw [w_vector_add]
    rfl
  have B : execWords [0x54fffba1] b =
      if !b.pstate.z then b.setPC (b.pc+(-140#64)) else b.advancePC := rfl
  have Z : b.pstate.z=(s.regs.read 13 == 8#64) := cmp64_zero _ _
  dsimp only
  rw [E,B,Z]
  by_cases h : s.regs.read 13=8
  · have F : (s.regs.read 13 == 8#64)=true := beq_iff_eq.mpr h
    rw [F,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r h13 h12 h11
      change (if r=11 then _ else if r=12 then _ else if r=13 then _ else s.regs.read r)=_
      rw [ite_eq_right h11,ite_eq_right h12,ite_eq_right h13]
    · change s.pc+4#64+4#64+4#64+4#64=_
      rw [hp]; decide
  · have F : (s.regs.read 13 == 8#64)=false := Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
    rw [F,ite_eq_right h]
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r h13 h12 h11
      change (if r=11 then _ else if r=12 then _ else if r=13 then _ else s.regs.read r)=_
      rw [ite_eq_right h11,ite_eq_right h12,ite_eq_right h13]
    · change s.pc+4#64+4#64+4#64+(-140#64)=_
      rw [hp]; decide

#print axioms w_vector_advance
theorem w_vector_tail_dispatch (s : Arm64.State) (hp : s.pc=0x1028c70) :
    let t := execWords [0xeb09015f,0x540002e0] s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 10=s.regs.read 9 then 0x1028cd0 else 0x1028c78) ∧ t.sp=s.sp := by
  let a := (s.setPState (AddWithCarry64 (s.regs.read 10) (~~~s.regs.read 9) true).2).advancePC
  have E : execWords [0xeb09015f] s=a := by
    change (s.setPState (AddWithCarry64 (s.regs.read 10) (~~~(s.regs.read 9 <<< 0)) true).2).advancePC = _
    rw [BitVec.shiftLeft_zero]
  have B : execWords [0x540002e0] a=if a.pstate.z then a.setPC (a.pc+92#64) else a.advancePC := rfl
  have Z : a.pstate.z=(s.regs.read 10 == s.regs.read 9) := cmp64_zero _ _
  dsimp only
  rw [exec_cons,E,B,Z]
  by_cases h : s.regs.read 10=s.regs.read 9
  · rw [show (s.regs.read 10 == s.regs.read 9)=true from beq_iff_eq.mpr h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_,rfl⟩
    change s.pc+4#64+92#64=_
    rw [hp]; decide
  · rw [show (s.regs.read 10 == s.regs.read 9)=false from Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e)),ite_eq_right h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_,rfl⟩
    change s.pc+4#64+4#64=_
    rw [hp]; decide

#print axioms w_vector_tail_dispatch

theorem w_vector_advance_sp (s : Arm64.State) :
    (execWords wVectorAdvanceWords s).sp=s.sp := by
  let a := ((s.writeReg64 (.gpr 13) (s.regs.read 13-8#64)).setPState
        (AddWithCarry64 (s.regs.read 13) (~~~8#64) true).2).advancePC
  let b := (((a.writeReg64 (.gpr 12) (a.regs.read 12+32#64)).advancePC).writeReg64
        (.gpr 11) (a.regs.read 11+16#64)).advancePC
  have E : execWords wVectorAdvanceWords s = execWords [0x54fffba1] b := by
    rw [show wVectorAdvanceWords=[0xf10021ad,0x9100818c,0x9100416b,0x54fffba1] by decide,exec_cons,w_vector_sub]
    change execWords ([0x9100818c,0x9100416b]++[0x54fffba1]) a = _
    unfold execWords
    rw [List.foldl_append]
    change execWords [0x54fffba1] (execWords [0x9100818c,0x9100416b] a)=_
    rw [w_vector_add]
    rfl
  rw [E]
  change (if !b.pstate.z then b.setPC (b.pc+(-140#64)) else b.advancePC).sp=_
  split <;> rfl

#print axioms w_vector_advance_sp

end StereoApprox.Canonical
