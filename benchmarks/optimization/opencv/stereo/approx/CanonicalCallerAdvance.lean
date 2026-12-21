import CanonicalCallerDispatch

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def fallbackAdvanceWords := callerFallbackControlWords.take 4

private theorem add64_exact (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
  change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
  bv_decide

private theorem sub64_exact (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1=a-b := by
  change ((1#65+((~~~b).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
  bv_decide

private theorem adv_out (s : Arm64.State) : execWords [0x91003129] s =
    (s.writeReg64 (.gpr 9) (s.regs.read 9+12#64)).advancePC := by
  change (s.writeReg64 (.gpr 9) (AddWithCarry64 (s.regs.read 9) 12#64 false).1).advancePC=_
  rw [add64_exact]

private theorem adv_x (s : Arm64.State) : execWords [0x9100116b] s =
    (s.writeReg64 (.gpr 11) (s.regs.read 11+4#64)).advancePC := by
  change (s.writeReg64 (.gpr 11) (AddWithCarry64 (s.regs.read 11) 4#64 false).1).advancePC=_
  rw [add64_exact]

private theorem adv_count (s : Arm64.State) : execWords [0xf1000508] s =
    ((s.writeReg64 (.gpr 8) (s.regs.read 8-1#64)).setPState
      (AddWithCarry64 (s.regs.read 8) (~~~1#64) true).2).advancePC := by
  change ((s.writeReg64 (.gpr 8) (AddWithCarry64 (s.regs.read 8) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.regs.read 8) (~~~1#64) true).2).advancePC=_
  rw [sub64_exact]

private theorem adv_branch (s : Arm64.State) : execWords [0x54ffe140] s =
    if s.pstate.z then s.setPC (s.pc+(-984#64)) else s.advancePC := rfl

theorem fallback_advance (s : Arm64.State) (hp : s.pc=0x1028f30) :
    let t := execWords fallbackAdvanceWords s
    t.regs.read 9=s.regs.read 9+12#64 ∧ t.regs.read 11=s.regs.read 11+4#64 ∧
    t.regs.read 8=s.regs.read 8-1#64 ∧ t.mem=s.mem ∧
    t.pc=(if s.regs.read 8=1 then 0x1028b64 else 0x1028f40) := by
  let a := (s.writeReg64 (.gpr 9) (s.regs.read 9+12#64)).advancePC
  let b := (a.writeReg64 (.gpr 11) (a.regs.read 11+4#64)).advancePC
  let c := ((b.writeReg64 (.gpr 8) (b.regs.read 8-1#64)).setPState
      (AddWithCarry64 (b.regs.read 8) (~~~1#64) true).2).advancePC
  have Z : c.pstate.z = (s.regs.read 8 == 1#64) := cmp64_zero _ _
  dsimp only
  rw [show fallbackAdvanceWords = [0x91003129,0x9100116b,0xf1000508,0x54ffe140] by decide,
    exec_cons,adv_out,exec_cons,adv_x,exec_cons,adv_count]
  change (execWords [0x54ffe140] c).regs.read 9 = _ ∧ _
  rw [adv_branch,Z]
  by_cases h : s.regs.read 8=1
  · have hh : (s.regs.read 8 == 1#64)=true := beq_iff_eq.mpr h
    rw [hh,ite_eq_left rfl,ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,by change s.pc+4#64+4#64+4#64+(-984#64)=_; rw [hp]; decide⟩
  · have hh : (s.regs.read 8 == 1#64)=false := by exact Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
    rw [hh,ite_eq_right h]
    exact ⟨rfl,rfl,rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64=_; rw [hp]; decide⟩

/-- The counted advance preserves all other integer and SIMD registers. -/
theorem fallback_advance_frame (s : Arm64.State) :
    let t := execWords fallbackAdvanceWords s
    (∀ r : BitVec 5, r ≠ 8 → r ≠ 9 → r ≠ 11 → t.regs.read r = s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r = s.readVReg64 r) := by
  dsimp only
  rw [show fallbackAdvanceWords = [0x91003129,0x9100116b,0xf1000508,0x54ffe140] by decide,
    exec_cons,adv_out,exec_cons,adv_x,exec_cons,adv_count,adv_branch]
  split <;> constructor
  all_goals intros
  all_goals simp_all [Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.setPState, Arm64.State.readVReg64, Arm64.State.readVReg128, Arm64.RegFile.read, Arm64.RegFile.write]

end StereoApprox.Canonical
