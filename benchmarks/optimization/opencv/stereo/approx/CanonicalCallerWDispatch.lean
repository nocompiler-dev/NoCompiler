import CanonicalCallerWCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem w_dispatch_carry (v : BitVec 32) :
    (AddWithCarry32 v (~~~8#32) true).2.c=decide (8≤v.toNat) := by
  change (1#33+((~~~8#32).zeroExtend 33+v.zeroExtend 33)).msb=decide (8#32≤v)
  bv_decide

private theorem w_dispatch_count (s : Arm64.State) :
    execWords [0x2a0303e9] s=
      (s.writeReg64 (.gpr 9) ((s.regs.read 3).truncate 32 |>.zeroExtend 64)).advancePC := by
  change (s.writeReg .W32 (.gpr 9)
    (((0#64 ||| shiftVal .W32 (((s.regs.read 3).truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64)).advancePC=_
  simp [shiftVal,shift32,State.writeReg]

theorem w_dispatch_frame (s : Arm64.State) (hp : s.pc=0x1028ba0) :
    let t := execWords callerWDispatchWords s
    t.regs.read 9=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if 8≤((s.regs.read 3).truncate 32).toNat then 0x1028bc0 else 0x1028bac) := by
  let a := (s.writeReg64 (.gpr 9) ((s.regs.read 3).truncate 32 |>.zeroExtend 64)).advancePC
  let b := (a.setPState (AddWithCarry32 ((a.regs.read 3).truncate 32) (~~~8#32) true).2).advancePC
  have E : execWords [0x7100207f] a=b := by
    change execAddSubImm .W32 .SUBS .xzr (.gpr 3) 8 false a = _
    have H : (a.readReg .W32 (.gpr 3)).truncate 32 = (a.regs.read 3).truncate 32 := by
      change (((a.regs.read 3).truncate 32).zeroExtend 64).truncate 32=_
      simp
    unfold b execAddSubImm evalAddSub
    dsimp only
    rw [H]
    rfl
  have B : execWords [0x540000c2] b=if b.pstate.c then b.setPC (b.pc+24#64) else b.advancePC := rfl
  have C : b.pstate.c=decide (8≤((s.regs.read 3).truncate 32).toNat) := w_dispatch_carry _
  dsimp only
  rw [show callerWDispatchWords=[0x2a0303e9,0x7100207f,0x540000c2] by decide,exec_cons,w_dispatch_count,exec_cons,E,B,C]
  by_cases h : 8≤((s.regs.read 3).truncate 32).toNat
  · rw [show decide (8≤((s.regs.read 3).truncate 32).toNat)=true from decide_eq_true h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r h9; change (if r=9 then _ else s.regs.read r)=_; rw [ite_eq_right h9]
    · change s.pc+4#64+4#64+24#64=_; rw [hp]; decide
  · rw [show decide (8≤((s.regs.read 3).truncate 32).toNat)=false from decide_eq_false h,ite_eq_right h]
    refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r h9; change (if r=9 then _ else s.regs.read r)=_; rw [ite_eq_right h9]
    · change s.pc+4#64+4#64+4#64=_; rw [hp]; decide

theorem w_small_setup (s : Arm64.State) (hp : s.pc=0x1028bac) :
    let t := execWords callerWSmallWords s
    t.regs.read 10=0 ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1028c78 := by
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
  · change 0#64 ||| shiftVal .W64 0 .LSL 0=_
    decide
  · intro r h10; change (if r=10 then _ else s.regs.read r)=_; rw [ite_eq_right h10]
  · change s.pc+4#64+200#64=_
    rw [hp]; decide

#print axioms w_dispatch_frame
#print axioms w_small_setup

end StereoApprox.Canonical
