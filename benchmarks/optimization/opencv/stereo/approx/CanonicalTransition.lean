import CanonicalScalarControl
import CanonicalELF

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

private theorem load_prefix_count (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) :
    execWords [0xf94033ea] s = (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+96#64))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+96#64) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+96#64))).advancePC) = _
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem compare_prefix_count (s : Arm64.State) : execWords [0xeb1c015f] s =
    (s.setPState (AddWithCarry64 (s.regs.read 10) (~~~s.regs.read 28) true).2).advancePC := by
  change ((s.writeReg64 .xzr (AddWithCarry64 (s.regs.read 10) (~~~shiftVal .W64 (s.regs.read 28) .LSL 0) true).1).setPState
    (AddWithCarry64 (s.regs.read 10) (~~~shiftVal .W64 (s.regs.read 28) .LSL 0) true).2).advancePC = _
  rw [show shiftVal .W64 (s.regs.read 28) .LSL 0 = s.regs.read 28 by simp [shiftVal,shift64]]
  rfl

private theorem reset_one (s : Arm64.State) : execWords [0x1e6e1009] s =
    (s.writeVReg64 9 0x3ff0000000000000).advancePC := rfl

private theorem branch_row_done (s : Arm64.State) : execWords [0x54fff000] s =
    if s.pstate.z then s.setPC (s.pc+(-512#64)) else s.advancePC := by rfl

/-- The actual post-vector exit loads the rounded column count from the
stack, compares against the real width and resets the scalar FP64 one. -/
theorem vector_exit_prefix (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) :
    let t := execWords (standardVectorExitWords.take 4) s
    t.regs.read 10 = s.mem.read64 (s.sp+96#64) ∧ t.readVReg64 9 = 0x3ff0000000000000 ∧ t.mem = s.mem ∧
    t.pc = if s.mem.read64 (s.sp+96#64) = s.regs.read 28 then s.pc+(-500#64) else s.pc+16#64 := by
  let a := (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+96#64))).advancePC
  let b := (a.setPState (AddWithCarry64 (a.regs.read 10) (~~~a.regs.read 28) true).2).advancePC
  let c := (b.writeVReg64 9 0x3ff0000000000000).advancePC
  have Z : c.pstate.z = (s.mem.read64 (s.sp+96#64) == s.regs.read 28) := by
    change (AddWithCarry64 (s.mem.read64 (s.sp+96#64)) (~~~s.regs.read 28) true).2.z = _
    exact cmp64_zero _ _
  have E : execWords (standardVectorExitWords.take 4) s = if c.pstate.z then c.setPC (c.pc+(-512#64)) else c.advancePC := by
    rw [show standardVectorExitWords.take 4 = [0xf94033ea,0xeb1c015f,0x1e6e1009,0x54fff000] by decide,
      exec_cons,load_prefix_count s ha hr,exec_cons,compare_prefix_count,exec_cons,reset_one,branch_row_done]
  dsimp only
  rw [E,Z]
  simp only [beq_iff_eq]
  split
  · refine ⟨rfl,rfl,rfl,?_⟩; change s.pc+4#64+4#64+4#64+(-512#64) = _; bv_omega
  · refine ⟨rfl,rfl,rfl,?_⟩; change s.pc+4#64+4#64+4#64+4#64 = _; bv_omega

private theorem add64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a+b := by
  change ((0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).truncate 64) = _
  bv_decide

/-- Tail setup from the real standard loop: calculate the Y-coordinate
pointer from the original row base and the number of vector pixels. -/
theorem standard_scalar_setup (s : Arm64.State) :
    let t := execWords (standardScalarEntryWords.drop 1) s
    t.regs.read 11 = s.regs.read 27+((s.regs.read 10).truncate 32).zeroExtend 64*12+4 ∧
    t.regs.read 10 = s.regs.read 10 ∧ t.mem = s.mem ∧ t.pc = s.pc+20#64 := by
  refine ⟨?_,rfl,rfl,?_⟩
  · change (AddWithCarry64 (s.regs.read 27+((s.regs.read 10).truncate 32).zeroExtend 64*12) 4 false).1 = _
    exact add64 _ _
  · change s.pc+4#64+4#64+4#64+4#64+4#64 = _; bv_omega

/-- The short path initializes the first scalar column to zero. -/
theorem standard_short_setup (s : Arm64.State) :
    let t := execWords standardScalarEntryWords s
    t.regs.read 10 = 0 ∧ t.regs.read 11 = s.regs.read 27+4#64 ∧ t.mem = s.mem ∧ t.pc = s.pc+24#64 := by
  let a := (s.writeReg64 (.gpr 10) 0).advancePC
  have A : execWords [0xaa1f03ea] s = a := by
    change (s.writeReg64 (.gpr 10) (0#64 ||| shiftVal .W64 0 .LSL 0)).advancePC = _
    rw [show 0#64 ||| shiftVal .W64 0 .LSL 0 = 0#64 by decide]
    rfl
  have B := standard_scalar_setup a
  have H : execWords standardScalarEntryWords s = execWords (standardScalarEntryWords.drop 1) a := by
    calc
      _ = execWords ([0xaa1f03ea] ++ standardScalarEntryWords.drop 1) s := rfl
      _ = _ := by rw [exec_append,A]
  dsimp only
  rw [H]
  refine ⟨B.2.1.trans (by rfl),?_,B.2.2.1.trans (by rfl),?_⟩
  · rw [B.1]
    change s.regs.read 27+0#64*12+4 = _
    simp
  · rw [B.2.2.2]; change s.pc+4#64+20#64 = _; bv_omega

end StereoApprox.Canonical
