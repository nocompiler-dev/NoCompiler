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

theorem vector_exit_fetch_prefix_frame (s : State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) (j : Fin 4) :
    let t := execWords ((standardVectorExitWords.take 4).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show (standardVectorExitWords.take 4).take 1=[0xf94033ea] by decide,load_prefix_count s ha hr]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show (standardVectorExitWords.take 4).take 2=[0xf94033ea,0xeb1c015f] by decide,
      exec_cons,load_prefix_count s ha hr,compare_prefix_count]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show (standardVectorExitWords.take 4).take 3=[0xf94033ea,0xeb1c015f,0x1e6e1009] by decide,
      exec_cons,load_prefix_count s ha hr,exec_cons,compare_prefix_count,reset_one]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

theorem vector_exit_status (s : State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) :
    (execWords (standardVectorExitWords.take 4) s).status=s.status := by
  rw [show standardVectorExitWords.take 4=[0xf94033ea,0xeb1c015f,0x1e6e1009,0x54fff000] by decide,
    exec_cons,load_prefix_count s ha hr,exec_cons,compare_prefix_count,exec_cons,reset_one,branch_row_done]
  split <;> rfl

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

private theorem vector_exit_prefix_reg (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) (r : BitVec 5) (hne : r≠10) :
    (execWords (standardVectorExitWords.take 4) s).regs.read r=s.regs.read r := by
  rw [show standardVectorExitWords.take 4 = [0xf94033ea,0xeb1c015f,0x1e6e1009,0x54fff000] by decide,
    exec_cons,load_prefix_count s ha hr,exec_cons,compare_prefix_count,exec_cons,reset_one,branch_row_done]
  split <;> change (if r=10 then _ else s.regs.read r)=_ <;> rw [ite_eq_right hne]

private theorem vector_exit_jump (a : Arm64.State) :
    let b := execWords [0x17ffff4f] a
    b.pc=a.pc+(-708#64) ∧ b.regs=a.regs ∧ b.mem=a.mem := by
  have E : execWords [0x17ffff4f] a = a.setPC (a.pc+(-708#64)) := rfl
  dsimp only
  simp only [E,State.setPC,and_self]

/-- Actual post-vector branch and scalar setup for a nonempty suffix. -/
theorem standard_vector_to_scalar (s : Arm64.State) (start : Nat)
    (hs : start<2593) (hpc : s.pc=0x158460#64)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+96#64) 8=true)
    (hc : s.mem.read64 (s.sp+96#64)=BitVec.ofNat 64 start)
    (hne : BitVec.ofNat 64 start≠s.regs.read 28) :
    let t := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) s
    t.pc=0x1581c0#64 ∧ t.mem=s.mem ∧
    t.regs.read 10=BitVec.ofNat 64 start ∧
    scalarOutBase t=s.regs.read 27+BitVec.ofNat 64 (12*start) := by
  let a := execWords (standardVectorExitWords.take 4) s
  let b := execWords [0x17ffff4f] a
  have A := vector_exit_prefix s ha hr
  have P : a.pc=0x158470#64 := by
    rw [A.2.2.2,hc,ite_eq_right hne,hpc]; decide
  have B := vector_exit_jump a
  change b.pc=a.pc+(-708#64) ∧ b.regs=a.regs ∧ b.mem=a.mem at B
  have C := standard_scalar_setup b
  have E : execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) s =
      execWords (standardScalarEntryWords.drop 1) b := by
    rw [show standardVectorExitWords = standardVectorExitWords.take 4 ++ [0x17ffff4f] by decide,
      List.append_assoc,exec_append,exec_append]
  have bp : b.pc=0x1581ac#64 := by rw [B.1,P]; decide
  have br : b.regs.read 27=s.regs.read 27 := by
    rw [B.2.1]
    exact vector_exit_prefix_reg s ha hr 27 (by decide)
  have bi : b.regs.read 10=BitVec.ofNat 64 start := by rw [B.2.1]; exact A.1.trans hc
  dsimp only
  rw [E]
  refine ⟨by rw [C.2.2.2,bp]; decide, C.2.2.1.trans (B.2.2.trans A.2.2.1),
    C.2.1.trans bi,?_⟩
  unfold scalarOutBase
  rw [C.1,br,bi]
  have Z : ((BitVec.ofNat 64 start).truncate 32).zeroExtend 64=BitVec.ofNat 64 start := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show start<2^32 by omega),Nat.mod_eq_of_lt (show start<2^64 by omega)]
  rw [Z,BitVec.ofNat_mul]
  bv_omega

private theorem vector_exit_prefix_simd (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) (r : BitVec 5) (hne : r≠9) :
    (execWords (standardVectorExitWords.take 4) s).readVReg64 r=s.readVReg64 r := by
  rw [show standardVectorExitWords.take 4 = [0xf94033ea,0xeb1c015f,0x1e6e1009,0x54fff000] by decide,
    exec_cons,load_prefix_count s ha hr,exec_cons,compare_prefix_count,exec_cons,reset_one,branch_row_done]
  split <;> change ((if r=9 then _ else s.readVReg128 r) : BitVec 128).truncate 64=_ <;>
    rw [ite_eq_right hne] <;> rfl

private theorem scalar_setup_simd (s : Arm64.State) (r : BitVec 5) :
    (execWords (standardScalarEntryWords.drop 1) s).readVReg64 r=s.readVReg64 r := by rfl

private theorem scalar_setup_reg (s : Arm64.State) (r : BitVec 5) (hne : r≠11) :
    (execWords (standardScalarEntryWords.drop 1) s).regs.read r=s.regs.read r := by
  change (if r=11 then _ else if r=11 then _ else if r=11 then _ else s.regs.read r)=_
  rw [ite_eq_right hne,ite_eq_right hne,ite_eq_right hne]

private theorem vector_exit_jump_simd (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x17ffff4f] s).readVReg64 r=s.readVReg64 r := by
  simp only [show execWords [0x17ffff4f] s = s.setPC (s.pc+(-708#64)) by rfl, State.setPC, State.readVReg64, State.readVReg128]

/-- All live scalar-tail input registers survive the measured dispatch;
D9 is reinitialized to the exact FP64 one. -/
theorem standard_vector_to_scalar_frame (s : Arm64.State)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+96#64) 8=true) :
    let t := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) s
    (∀ r : BitVec 5, r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠9 → t.readVReg64 r=s.readVReg64 r) ∧
    t.readVReg64 9=0x3ff0000000000000 := by
  let a := execWords (standardVectorExitWords.take 4) s
  let b := execWords [0x17ffff4f] a
  have E : execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) s =
      execWords (standardScalarEntryWords.drop 1) b := by
    rw [show standardVectorExitWords = standardVectorExitWords.take 4 ++ [0x17ffff4f] by decide,
      List.append_assoc,exec_append,exec_append]
  have B := vector_exit_jump a
  have A := vector_exit_prefix s ha hr
  dsimp only
  rw [E]
  refine ⟨?_,?_,?_⟩
  · intro r h10 h11
    rw [scalar_setup_reg b r h11,B.2.1]
    exact vector_exit_prefix_reg s ha hr r h10
  · intro r h9
    rw [scalar_setup_simd,vector_exit_jump_simd]
    exact vector_exit_prefix_simd s ha hr r h9
  · rw [scalar_setup_simd,vector_exit_jump_simd]
    exact A.2.1

/-- The measured short setup changes only the scalar loop index and output
pointer among its GPRs, preserving all SIMD constants. -/
theorem standard_short_setup_frame (s : Arm64.State) :
    let t := execWords standardScalarEntryWords s
    (∀ r : BitVec 5, r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg64 (.gpr 10) 0).advancePC
  have A : execWords [0xaa1f03ea] s = a := by
    change (s.writeReg64 (.gpr 10) (0#64 ||| shiftVal .W64 0 .LSL 0)).advancePC = _
    rw [show 0#64 ||| shiftVal .W64 0 .LSL 0 = 0#64 by decide]
    rfl
  have H : execWords standardScalarEntryWords s = execWords (standardScalarEntryWords.drop 1) a := by
    calc
      _ = execWords ([0xaa1f03ea] ++ standardScalarEntryWords.drop 1) s := rfl
      _ = _ := by rw [exec_append,A]
  dsimp only
  rw [H]
  refine ⟨?_,?_⟩
  · intro r h10 h11
    rw [scalar_setup_reg a r h11]
    change (if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h10]
  · intro r
    rw [scalar_setup_simd]
    rfl

end StereoApprox.Canonical
