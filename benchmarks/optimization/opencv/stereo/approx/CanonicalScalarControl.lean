import CanonicalScalarMachine
import Std.Tactic.BVDecide

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

private theorem add64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a+b := by
  change ((0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).truncate 64) = _
  bv_decide
private theorem sub64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a-b := by
  change ((1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64) = _
  bv_decide
theorem cmp64_zero (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub64]
  bv_decide

private theorem increment_index (s : Arm64.State) : execWords [0x9100054a] s =
    (s.writeReg64 (.gpr 10) (s.regs.read 10+1#64)).advancePC := by
  change (s.writeReg64 (.gpr 10) (AddWithCarry64 (s.regs.read 10) 1 false).1).advancePC = _
  rw [add64]
  rfl
private theorem compare_index (s : Arm64.State) : execWords [0xeb0a039f] s =
    (s.setPState (AddWithCarry64 (s.regs.read 28) (~~~s.regs.read 10) true).2).advancePC := by
  change ((s.writeReg64 .xzr (AddWithCarry64 (s.regs.read 28) (~~~shiftVal .W64 (s.regs.read 10) .LSL 0) true).1).setPState
    (AddWithCarry64 (s.regs.read 28) (~~~shiftVal .W64 (s.regs.read 10) .LSL 0) true).2).advancePC = _
  rw [show shiftVal .W64 (s.regs.read 10) .LSL 0 = s.regs.read 10 by simp [shiftVal,shift64]]
  rfl
private theorem increment_output (s : Arm64.State) : execWords [0x9100316b] s =
    (s.writeReg64 (.gpr 11) (s.regs.read 11+12#64)).advancePC := by
  change (s.writeReg64 (.gpr 11) (AddWithCarry64 (s.regs.read 11) 12 false).1).advancePC = _
  rw [add64]
  rfl
private theorem branch_flip (z : Bool) (a b : Arm64.State) :
    (if !z then a else b) = (if z then b else a) := by cases z <;> rfl

private theorem branch_next (s : Arm64.State) : execWords [0x54fffac1] s =
    if s.pstate.z = true then s.advancePC else s.setPC (s.pc+(-168#64)) := by
  change exec (.bCond .NE (-168#64)) s = _
  exact branch_flip s.pstate.z (s.setPC (s.pc+(-168#64))) s.advancePC

def standardScalarControl := (standardScalarWords.drop 39).take 4

/-- The actual decoded control increments the column, advances XYZ twelve
bytes and compares the new column to the fixed width. -/
theorem scalar_control_effect (s : Arm64.State) :
    let t := execWords standardScalarControl s
    t.regs = (s.regs.write 10 (s.regs.read 10+1#64)).write 11 (s.regs.read 11+12#64) ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = if s.regs.read 28 = s.regs.read 10+1#64 then s.pc+16#64 else s.pc+(-156#64) := by
  let a := (s.writeReg64 (.gpr 10) (s.regs.read 10+1#64)).advancePC
  let b := (a.setPState (AddWithCarry64 (a.regs.read 28) (~~~a.regs.read 10) true).2).advancePC
  let q := (b.writeReg64 (.gpr 11) (b.regs.read 11+12#64)).advancePC
  have hq : execWords (standardScalarControl.take 3) s = q := by
    rw [show standardScalarControl.take 3 = [0x9100054a,0xeb0a039f,0x9100316b] by decide,
      exec_cons,increment_index,exec_cons,compare_index,increment_output]
  have hp : q.pstate.z = (s.regs.read 28 == s.regs.read 10+1#64) := by
    change (AddWithCarry64 (s.regs.read 28) (~~~(s.regs.read 10+1#64)) true).2.z = _
    exact cmp64_zero _ _
  have hg : execWords standardScalarControl s = if s.regs.read 28 = s.regs.read 10+1#64 then q.advancePC else q.setPC (q.pc+(-168#64)) := by
    rw [show standardScalarControl = standardScalarControl.take 3 ++ [0x54fffac1] by decide,exec_append,hq,branch_next,hp]
    simp only [beq_iff_eq]
  dsimp only
  rw [hg]
  split
  · refine ⟨rfl,rfl,rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64 = _; bv_omega
  · refine ⟨rfl,rfl,rfl,?_⟩
    change s.pc+4#64+4#64+4#64+(-168#64) = _; bv_omega

/-- Complete iteration including the measured back edge. -/
theorem scalar_iteration_pixel (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536)
    (h : StandardScalarHead s width height x y d m) (hp : s.pc = 0x1581c0#64) :
    let f := execWords standardScalarWords s
    let p := standardPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
    (∀ c < 3, f.mem.read32 (scalarOutBase s+BitVec.ofNat 64 (4*c)) =
      if c=0 then p.1 else if c=1 then p.2.1 else p.2.2) ∧
    f.regs = (s.regs.write 10 (s.regs.read 10+1#64)).write 11 (s.regs.read 11+12#64) ∧
    f.status = s.status ∧
    f.pc = (if s.regs.read 28 = s.regs.read 10+1#64 then 0x15826c#64 else 0x1581c0#64) ∧
    (∀ a, 12 ≤ (a-scalarOutBase s).toNat → f.mem.read8 a = s.mem.read8 a) := by
  let b := execWords standardScalarBlock s
  let f := execWords standardScalarControl b
  have B := standard_scalar_block_pixel s width height x y d m h
  dsimp only at B
  have C := scalar_control_effect b
  dsimp only at C
  have H : execWords standardScalarWords s = f := by
    rw [show standardScalarWords = standardScalarBlock ++ standardScalarControl by decide,exec_append]
  rw [H]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c hc; rw [C.2.1]; exact B.1 c hc
  · rw [C.1,B.2.1]
  · exact C.2.2.1.trans B.2.2.1
  · rw [C.2.2.2,B.2.1,B.2.2.2.1,hp]
    rfl
  · intro a ha; rw [C.2.1]; exact B.2.2.2.2 a ha

/-- Scalar control does not modify any SIMD register. -/
theorem scalar_control_live (s : Arm64.State) (r : BitVec 5) :
    (execWords standardScalarControl s).readVReg64 r=s.readVReg64 r := by
  rw [show standardScalarControl = [0x9100054a,0xeb0a039f,0x9100316b,0x54fffac1] by decide,
    exec_cons,increment_index,exec_cons,compare_index,exec_cons,increment_output,branch_next]
  split <;> rfl

theorem scalar_iteration_live (s : Arm64.State) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : StandardScalarHead s width height x y d m) :
    let f := execWords standardScalarWords s
    (∀ r : BitVec 5, r≠26 → r≠27 → r≠28 → r≠29 → r≠30 → f.readVReg64 r=s.readVReg64 r) ∧
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem f.mem := by
  let b := execWords standardScalarBlock s
  have B := standard_scalar_block_live s width height x y d m h
  have C := scalar_control_effect b
  dsimp only
  rw [show standardScalarWords = standardScalarBlock ++ standardScalarControl by decide,exec_append]
  exact ⟨fun r a b' c d' e => (scalar_control_live b r).trans (B.1 r a b' c d' e),
    by rw [C.2.1]; exact B.2⟩

end StereoApprox.Canonical
