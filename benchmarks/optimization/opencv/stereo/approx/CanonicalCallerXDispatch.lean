import CanonicalCallerXCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem x_dispatch_carry (v : BitVec 32) :
    (AddWithCarry32 v (~~~8#32) true).2.c=(decide (8≤v.toNat)) := by
  change (1#33+((~~~8#32).zeroExtend 33+v.zeroExtend 33)).msb=decide (8#32≤v)
  bv_decide

theorem x_dispatch (s : Arm64.State) (hp : s.pc=0x1028a14) :
    let t := execWords callerXDispatchWords s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if 8≤((s.regs.read 21).truncate 32).toNat then 0x1028a34 else 0x1028a1c) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 21).truncate 32) (~~~8#32) true).2).advancePC
  have E : execWords [0x710022bf] s=a := by
    change execAddSubImm .W32 .SUBS .xzr (.gpr 21) 8 false s = _
    have H : (s.readReg .W32 (.gpr 21)).truncate 32 = (s.regs.read 21).truncate 32 := by
      change (((s.regs.read 21).truncate 32).zeroExtend 64).truncate 32 = _
      simp
    unfold a execAddSubImm evalAddSub
    dsimp only
    rw [H]
    rfl
  have B : execWords [0x540000e2] a=if a.pstate.c then a.setPC (a.pc+28#64) else a.advancePC := rfl
  have C : a.pstate.c=decide (8≤((s.regs.read 21).truncate 32).toNat) := x_dispatch_carry _
  dsimp only
  rw [show callerXDispatchWords=[0x710022bf,0x540000e2] by decide,exec_cons,E,B,C]
  by_cases h : 8≤((s.regs.read 21).truncate 32).toNat
  · rw [show decide (8≤((s.regs.read 21).truncate 32).toNat)=true from decide_eq_true h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
    change s.pc+4#64+28#64=_
    rw [hp]; decide
  · rw [show decide (8≤((s.regs.read 21).truncate 32).toNat)=false from decide_eq_false h,ite_eq_right h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
    change s.pc+4#64+4#64=_
    rw [hp]; decide

theorem x_small_setup (s : Arm64.State) (hp : s.pc=0x1028a1c) :
    let t := execWords callerXSmallWords s
    t.regs.read 8=0 ∧ t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.pc=0x1028aa0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · change 0#64 ||| shiftVal .W64 0 .LSL 0=_
    decide
  · change s.pc+4#64+128#64=_
    rw [hp]; decide

#print axioms x_dispatch
#print axioms x_small_setup

end StereoApprox.Canonical
