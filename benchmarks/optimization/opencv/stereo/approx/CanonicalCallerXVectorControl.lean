import CanonicalCallerXVector

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem x_vector_count (s : Arm64.State) :
    execWords [0xf100214a] s =
      ((s.writeReg64 (.gpr 10) (s.regs.read 10-8#64)).setPState
        (AddWithCarry64 (s.regs.read 10) (~~~8#64) true).2).advancePC := by
  change ((s.writeReg64 (.gpr 10) (AddWithCarry64 (s.regs.read 10) (~~~8#64) true).1).setPState
    (AddWithCarry64 (s.regs.read 10) (~~~8#64) true).2).advancePC = _
  have H (a : BitVec 64) : (AddWithCarry64 a (~~~8#64) true).1=a-8#64 := by
    change ((1#65+((~~~8#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

private theorem x_vector_pointer (s : Arm64.State) :
    execWords [0x91008129] s =
      (s.writeReg64 (.gpr 9) (s.regs.read 9+32#64)).advancePC := by
  change (s.writeReg64 (.gpr 9) (AddWithCarry64 (s.regs.read 9) 32#64 false).1).advancePC=_
  have H (a : BitVec 64) : (AddWithCarry64 a 32#64 false).1=a+32#64 := by
    change ((0#65+((32#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

theorem x_vector_advance (s : Arm64.State) (hp : s.pc=0x1028a78) :
    let t := execWords (callerXVectorWords.drop 6) s
    t.regs.read 10=s.regs.read 10-8#64 ∧ t.regs.read 9=s.regs.read 9+32#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠2 → t.readVReg128 r=s.readVReg128 r) ∧
    (∀ i<4, lane32 (t.readVReg128 2) i =
      lane32 (s.readVReg128 2) i+lane32 (s.readVReg128 4) i) ∧
    t.pc=(if s.regs.read 10=8 then 0x1028a88 else 0x1028a60) := by
  let a := execWords [0x4ea48442] s
  let b := ((a.writeReg64 (.gpr 10) (a.regs.read 10-8#64)).setPState
        (AddWithCarry64 (a.regs.read 10) (~~~8#64) true).2).advancePC
  let c := (b.writeReg64 (.gpr 9) (b.regs.read 9+32#64)).advancePC
  have E : execWords (callerXVectorWords.drop 6) s=execWords [0x54fffee1] c := by
    rw [show callerXVectorWords.drop 6=[0x4ea48442,0xf100214a,0x91008129,0x54fffee1] by decide]
    simp only [exec_cons,x_vector_count,x_vector_pointer]
    rfl
  have B : execWords [0x54fffee1] c=if !c.pstate.z then c.setPC (c.pc+(-36#64)) else c.advancePC := rfl
  have Z : c.pstate.z=(s.regs.read 10 == 8#64) := cmp64_zero _ _
  have A : ∀ i<4, lane32 (a.readVReg128 2) i =
      lane32 (s.readVReg128 2) i+lane32 (s.readVReg128 4) i := by
    intro i hi
    exact x_vector_add_lane _ _ i hi
  have F : ∀ r : BitVec 5, r≠2 → a.readVReg128 r=s.readVReg128 r := by
    intro r hr
    change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right hr]
  dsimp only
  rw [E,B,Z]
  by_cases h : s.regs.read 10=8
  · rw [show (s.regs.read 10 == 8#64)=true from beq_iff_eq.mpr h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,rfl,?_,F,A,?_⟩
    · intro r h10 h9
      change (if r=9 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h9,ite_eq_right h10]
    · change s.pc+4#64+4#64+4#64+4#64=_
      rw [hp]; decide
  · rw [show (s.regs.read 10 == 8#64)=false from Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e)),ite_eq_right h]
    refine ⟨rfl,rfl,rfl,rfl,?_,F,A,?_⟩
    · intro r h10 h9
      change (if r=9 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h9,ite_eq_right h10]
    · change s.pc+4#64+4#64+4#64+(-36#64)=_
      rw [hp]; decide

#print axioms x_vector_advance

end StereoApprox.Canonical
