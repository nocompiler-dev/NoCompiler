import CanonicalCallerReturn

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Reload the actual Mat column count after returning from the row kernel
and branch to the common fallback setup. -/
theorem caller_return_width (s : Arm64.State) (pc : s.pc=0x1028d40#64)
    (hr : s.mem.canRead (s.regs.read 22+12#64) 4=true) :
    let t := execWords callerReturnWords s
    t.pc=0x1028eb4#64 ∧ t.regs.read 3=(s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧ (∀ r : BitVec 5, r≠3 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg32 (.gpr 3) (s.mem.read32 (s.regs.read 22+12#64))).advancePC
  have E : execWords [0xb9400ec3] s=a := by
    change (if !(s.mem.canRead (s.regs.read 22+12#64) 4) then s.setStatus (.Exception "permission fault") else
      (s.writeReg .W32 (.gpr 3) ((s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64)).advancePC)=_
    simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false]
    unfold a State.writeReg State.writeReg32
    simp
  have B : execWords [0x1400005c] a=a.setPC (a.pc+368#64) := rfl
  dsimp only
  rw [show callerReturnWords=[0xb9400ec3,0x1400005c] by decide,exec_cons,E,B]
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+368#64=_
    rw [pc]; decide
  · intro r hr
    change (if r=3 then _ else s.regs.read r)=_
    rw [ite_eq_right hr]

private theorem fallback_setup_cmp (s : Arm64.State) :
    execWords [0x7100047f] s=(s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 3) 1 false s=_
  have H : (s.readReg .W32 (.gpr 3)).truncate 32=(s.regs.read 3).truncate 32 := by
    change (((s.regs.read 3).truncate 32).zeroExtend 64).truncate 32=_
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

/-- Positive width reaches the measured fallback setup body. -/
theorem caller_fallback_positive (s : Arm64.State) (pc : s.pc=0x1028eb4#64)
    (hw : ((s.regs.read 3).truncate 32).slt 1#32=false) :
    let t := execWords (callerFallbackSetupWords.take 2) s
    t.pc=0x1028ebc#64 ∧ t.regs=s.regs ∧ t.mem=s.mem ∧ t.sp=s.sp ∧ t.vregs=s.vregs := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  have E : execWords [0x54ffe56b] a=a.advancePC := by
    change (if ConditionHolds .LT (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2
      then _ else _)=_
    rw [cmp_one_lt,hw]
    rfl
  dsimp only
  rw [show callerFallbackSetupWords.take 2=[0x7100047f,0x54ffe56b] by decide,
    exec_cons,fallback_setup_cmp,E]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  change s.pc+4#64+4#64=_
  rw [pc]; decide

end StereoApprox.Canonical
