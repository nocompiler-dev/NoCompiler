import CanonicalReferenceInit

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem reference_source_add (s : Arm64.State) :
    execWords [0x8b0a010c] s=(s.writeReg64 (.gpr 12) (s.regs.read 8+s.regs.read 10)).advancePC := by
  change (s.writeReg64 (.gpr 12) (AddWithCarry64 (s.regs.read 8)
    (shiftVal .W64 (s.regs.read 10) .LSL 0) false).1).advancePC=_
  rw [show shiftVal .W64 (s.regs.read 10) .LSL 0=s.regs.read 10 by simp [shiftVal,shift64]]
  have E (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
    change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [E]

private theorem reference_source_move (s : Arm64.State) :
    execWords [0xaa0c03e9] s=(s.writeReg64 (.gpr 9) (s.regs.read 12)).advancePC := by
  change (s.writeReg64 (.gpr 9) (0#64 ||| shiftVal .W64 (s.regs.read 12) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

private theorem ref_zero_extend_zero (a : BitVec 32) : a.zeroExtend 64=0#64 ↔ a=0#32 := by bv_decide

private theorem reference_source_branch (s : Arm64.State) :
    execWords [0x350013d9] s=
      if (s.regs.read 25).truncate 32≠0 then s.setPC (s.pc+632#64) else s.advancePC := by
  change (if ((s.readReg .W32 (.gpr 25)==0#64)!=true) then s.setPC (s.pc+632#64) else s.advancePC)=_
  change (if ((((s.regs.read 25).truncate 32).zeroExtend 64==0#64)!=true) then _ else _)=_
  simp [ref_zero_extend_zero]

/-- The measured CV_32F direct-source path selects the converted row in
place; it executes no arithmetic conversion or source write. -/
theorem reference_float_source (s : Arm64.State) (pc : s.pc=0x157ebc#64)
    (type : (s.regs.read 25).truncate 32=5#32) :
    let t := execWords standardFloatSourceWords s
    t.pc=0x15813c#64 ∧ t.regs.read 9=s.regs.read 8+s.regs.read 10 ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧ (∀ r : BitVec 5, r≠9 → r≠12 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg64 (.gpr 12) (s.regs.read 8+s.regs.read 10)).advancePC
  let b := (a.writeReg64 (.gpr 9) (a.regs.read 12)).advancePC
  have T : (b.regs.read 25).truncate 32≠0 := by
    change (s.regs.read 25).truncate 32≠0
    rw [type]; decide
  dsimp only
  rw [show standardFloatSourceWords=[0x8b0a010c,0xaa0c03e9,0x350013d9] by decide,
    exec_cons,reference_source_add,exec_cons,reference_source_move,reference_source_branch,ite_eq_left T]
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+4#64+632#64=_
    rw [pc]; decide
  · intro r h9 h12
    change (if r=9 then _ else if r=12 then _ else s.regs.read r)=_
    rw [ite_eq_right h9,ite_eq_right h12]

end StereoApprox.Canonical
