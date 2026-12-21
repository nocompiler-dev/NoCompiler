import RowVector
import Std.Tactic.BVDecide

/-! The measured scalar tails. The FP64 tail uses a two-lane FMUL for X/Y,
FCVTN for these two values, and a scalar FMUL/FCVT for Z. -/
namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem read_advance (s : Arm64.State) (r : BitVec 5) : s.advancePC.readVReg128 r = s.readVReg128 r := rfl
private theorem read_flags (s : Arm64.State) (r : BitVec 5) (f : BitVec 32) : (s.orFpsr f).readVReg128 r = s.readVReg128 r := rfl
private theorem read_write (s : Arm64.State) (r d : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 d v).readVReg128 r = if r = d then v else s.readVReg128 r := rfl

private theorem insertHigh (x y : BitVec 128) :
    (x &&& 0xffffffffffffffff#128) ||| ((getSimdLane y 64 0) <<< 64) = y.truncate 64 ++ x.truncate 64 := by
  unfold getSimdLane
  bv_decide

/-- The actual insertion word MOV v4.d[1], v0.d[0] packs Y with X. -/
private theorem insert_effect (s : Arm64.State) :
    execWords [0x6e180404] s = (s.writeVReg128 4 (s.readVReg64 0 ++ s.readVReg64 4)).advancePC := by
  change (s.writeVReg128 4 ((s.readVReg128 4 &&& 0xffffffffffffffff#128) |||
    ((getSimdLane (s.readVReg128 0) 64 0) <<< 64))).advancePC = _
  rw [insertHigh]; rfl

private theorem insert_read (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e180404] s).readVReg128 r = if r = 4 then s.readVReg64 0 ++ s.readVReg64 4 else s.readVReg128 r := by
  rw [insert_effect, read_advance, read_write]

private theorem effect_1e22c063 (s : Arm64.State) : execWords [0x1e22c063] s =
    ((s.writeVReg64 3 (evalFpCvt32To64 (s.readVReg32 3))).orFpsr (evalFpCvt32To64Flags (s.readVReg32 3))).advancePC := by rfl

private theorem read_1e22c063 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e22c063] s).readVReg128 r = if r = 3 then (evalFpCvt32To64 (s.readVReg32 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e22c063, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e22c084 (s : Arm64.State) : execWords [0x1e22c084] s =
    ((s.writeVReg64 4 (evalFpCvt32To64 (s.readVReg32 4))).orFpsr (evalFpCvt32To64Flags (s.readVReg32 4))).advancePC := by rfl

private theorem read_1e22c084 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e22c084] s).readVReg128 r = if r = 4 then (evalFpCvt32To64 (s.readVReg32 4)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e22c084, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e631843 (s : Arm64.State) : execWords [0x1e631843] s =
    ((s.writeVReg64 3 (evalFp2Op64 1 (s.readVReg64 2) (s.readVReg64 3))).orFpsr (evalFp2OpFlags64 1 (s.readVReg64 2) (s.readVReg64 3))).advancePC := by rfl

private theorem read_1e631843 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e631843] s).readVReg128 r = if r = 3 then (evalFp2Op64 1 (s.readVReg64 2) (s.readVReg64 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e631843, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e610863 (s : Arm64.State) : execWords [0x1e610863] s =
    ((s.writeVReg64 3 (evalFp2Op64 0 (s.readVReg64 3) (s.readVReg64 1))).orFpsr (evalFp2OpFlags64 0 (s.readVReg64 3) (s.readVReg64 1))).advancePC := by rfl

private theorem read_1e610863 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e610863] s).readVReg128 r = if r = 3 then (evalFp2Op64 0 (s.readVReg64 3) (s.readVReg64 1)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e610863, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e624063 (s : Arm64.State) : execWords [0x1e624063] s =
    ((s.writeVReg32 3 (evalFpCvt64To32 (s.readVReg64 3))).orFpsr (evalFpCvt64To32Flags (s.readVReg64 3))).advancePC := by rfl

private theorem read_1e624063 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e624063] s).readVReg128 r = if r = 3 then (evalFpCvt64To32 (s.readVReg64 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e624063, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e231843 (s : Arm64.State) : execWords [0x1e231843] s =
    ((s.writeVReg32 3 (evalFp2Op32 1 (s.readVReg32 2) (s.readVReg32 3))).orFpsr (evalFp2OpFlags32 1 (s.readVReg32 2) (s.readVReg32 3))).advancePC := by rfl

private theorem read_1e231843 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e231843] s).readVReg128 r = if r = 3 then (evalFp2Op32 1 (s.readVReg32 2) (s.readVReg32 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e231843, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e230884 (s : Arm64.State) : execWords [0x1e230884] s =
    ((s.writeVReg32 4 (evalFp2Op32 0 (s.readVReg32 4) (s.readVReg32 3))).orFpsr (evalFp2OpFlags32 0 (s.readVReg32 4) (s.readVReg32 3))).advancePC := by rfl

private theorem read_1e230884 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e230884] s).readVReg128 r = if r = 4 then (evalFp2Op32 0 (s.readVReg32 4) (s.readVReg32 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e230884, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e230805 (s : Arm64.State) : execWords [0x1e230805] s =
    ((s.writeVReg32 5 (evalFp2Op32 0 (s.readVReg32 0) (s.readVReg32 3))).orFpsr (evalFp2OpFlags32 0 (s.readVReg32 0) (s.readVReg32 3))).advancePC := by rfl

private theorem read_1e230805 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e230805] s).readVReg128 r = if r = 5 then (evalFp2Op32 0 (s.readVReg32 0) (s.readVReg32 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e230805, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e230823 (s : Arm64.State) : execWords [0x1e230823] s =
    ((s.writeVReg32 3 (evalFp2Op32 0 (s.readVReg32 1) (s.readVReg32 3))).orFpsr (evalFp2OpFlags32 0 (s.readVReg32 1) (s.readVReg32 3))).advancePC := by rfl

private theorem read_1e230823 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e230823] s).readVReg128 r = if r = 3 then (evalFp2Op32 0 (s.readVReg32 1) (s.readVReg32 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e230823, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_4fc39084 (s : Arm64.State) : execWords [0x4fc39084] s =
    ((s.writeVReg128 4 (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 3)).1).orFpsr (simdFpElem true true 0#2 2#2 (s.readVReg128 4) (s.readVReg128 4) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_4fc39084 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4fc39084] s).readVReg128 r = if r = 4 then (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_4fc39084, read_advance, read_flags, read_write]

private theorem effect_e616884 (s : Arm64.State) : execWords [0xe616884] s =
    ((s.writeVReg128 4 (simdFpCvt64 false true 0 (s.readVReg128 4)).1).orFpsr (simdFpCvt64 false true (s.readVReg128 4) (s.readVReg128 4)).2).advancePC := by rfl

private theorem read_e616884 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0xe616884] s).readVReg128 r = if r = 4 then (simdFpCvt64 false true 0 (s.readVReg128 4)).1 else s.readVReg128 r := by
  rw [effect_e616884, read_advance, read_flags, read_write]

def scalar64Arithmetic : List (BitVec 32) := [0x1e22c063, 0x1e22c084, 0x6e180404, 0x1e631843,
  0x4fc39084, 0x0e616884, 0x1e610863, 0x1e624063]
def scalar32Arithmetic : List (BitVec 32) := [0x1e231843, 0x1e230884, 0x1e230805, 0x1e230823]

def scalar64XY (x w : BitVec 32) (y : BitVec 64) : BitVec 128 :=
  let r := evalFp2Op64 1 0x3ff0000000000000 (evalFpCvt32To64 w)
  (simdFpCvt64 false true 0 (simdFpElem true true 0#2 2#2 0 (y ++ evalFpCvt32To64 x) (r.zeroExtend 128)).1).1

def scalar64Z (w : BitVec 32) (z : BitVec 64) : BitVec 32 :=
  evalFpCvt64To32 (evalFp2Op64 0 (evalFp2Op64 1 0x3ff0000000000000 (evalFpCvt32To64 w)) z)

private theorem trunc_extend32_64 (v : BitVec 32) : (v.zeroExtend 128).truncate 32 = v := by simp
private theorem trunc_extend64_64 (v : BitVec 64) : (v.zeroExtend 128).truncate 64 = v := by simp

/-- Actual scalar arithmetic produces packed X/Y in v4 and Z in v3. -/
theorem scalar64_outputs (s : Arm64.State) (h1 : s.readVReg64 2 = 0x3ff0000000000000) :
    let t := execWords scalar64Arithmetic s
    t.readVReg128 4 = scalar64XY (s.readVReg32 4) (s.readVReg32 3) (s.readVReg64 0) ∧
    t.readVReg32 3 = scalar64Z (s.readVReg32 3) (s.readVReg64 1) := by
  simp (config := {decide := true}) only [scalar64Arithmetic, exec_cons, read_1e22c063, read_1e22c084,
    insert_read, read_1e631843, read_4fc39084, read_e616884, read_1e610863, read_1e624063,
    State.readVReg32, State.readVReg64, trunc_extend32_64, trunc_extend64_64, scalar64XY, scalar64Z,
    ite_true, ite_false] at h1 ⊢
  rw [h1]; exact ⟨rfl,rfl⟩

/-- Actual scalar binary32 arithmetic leaves three separate scalar coordinates. -/
theorem scalar32_outputs (s : Arm64.State) (h1 : s.readVReg32 2 = 0x3f800000) :
    let t := execWords scalar32Arithmetic s
    t.readVReg32 4 = StereoApprox.reciprocalProductOrdered false false (s.readVReg32 4) (s.readVReg32 3) ∧
    t.readVReg32 5 = StereoApprox.reciprocalProductOrdered false false (s.readVReg32 0) (s.readVReg32 3) ∧
    t.readVReg32 3 = StereoApprox.reciprocalProductOrdered false false (s.readVReg32 1) (s.readVReg32 3) := by
  simp (config := {decide := true}) only [scalar32Arithmetic, exec_cons, read_1e231843, read_1e230884,
    read_1e230805, read_1e230823, State.readVReg32, trunc_extend32_64, ite_true, ite_false] at h1 ⊢
  rw [h1]; exact ⟨rfl,rfl,rfl⟩

private theorem lane64_pair0 (a b : BitVec 64) : lane64 (a ++ b) 0 = b := by unfold lane64 getSimdLane; bv_decide
private theorem lane64_pair1 (a b : BitVec 64) : lane64 (a ++ b) 1 = a := by unfold lane64 getSimdLane; bv_decide
private theorem lane64_extend0 (a : BitVec 64) : lane64 (a.zeroExtend 128) 0 = a := by unfold lane64 getSimdLane; bv_decide

theorem scalar64_XY_lanes (x w y : BitVec 32) :
    lane32 (scalar64XY x w (evalFpCvt32To64 y)) 0 = StereoApprox.project64to32Ordered false x w ∧
    lane32 (scalar64XY x w (evalFpCvt32To64 y)) 1 = StereoApprox.project64to32Ordered false y w := by
  unfold scalar64XY
  rw [narrow_lane _ 0 (by decide), narrow_lane _ 1 (by decide), mul64_elem0 _ _ 0 (by decide),
    mul64_elem0 _ _ 1 (by decide), lane64_pair0, lane64_pair1, lane64_extend0]
  exact ⟨rfl,rfl⟩

theorem scalar64_Z_lane (w z : BitVec 32) : scalar64Z w (evalFpCvt32To64 z) =
    StereoApprox.project64to32Ordered true z w := rfl

/-- All three scalar results satisfy the same finite error contract. -/
theorem scalar_coordinates_near (x w y z : BitVec 32)
    (hx : Numerator x) (hw : Denominator w) (hy : Numerator y) (hz : Numerator z) :
    Near (lane32 (scalar64XY x w (evalFpCvt32To64 y)) 0) (StereoApprox.reciprocalProductOrdered false false x w) ∧
    Near (lane32 (scalar64XY x w (evalFpCvt32To64 y)) 1) (StereoApprox.reciprocalProductOrdered false false y w) ∧
    Near (scalar64Z w (evalFpCvt32To64 z)) (StereoApprox.reciprocalProductOrdered false false z w) := by
  rw [(scalar64_XY_lanes x w y).1, (scalar64_XY_lanes x w y).2, scalar64_Z_lane]
  exact ⟨ordered_near false false x w hx hw, ordered_near false false y w hy hw,
    ordered_near true false z w hz hw⟩

private theorem read_reg_write (f : RegFile) (r d : BitVec 5) (v : BitVec 64) :
    (f.write d v).read r = if r = d then v else f.read r := rfl

private theorem frame_1e22c063 (s : Arm64.State) :
    (execWords [0x1e22c063] s).mem = s.mem ∧ (execWords [0x1e22c063] s).regs = s.regs ∧
    (execWords [0x1e22c063] s).pc = s.pc + 4#64 ∧ (execWords [0x1e22c063] s).status = s.status := by
  rw [effect_1e22c063]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e22c084 (s : Arm64.State) :
    (execWords [0x1e22c084] s).mem = s.mem ∧ (execWords [0x1e22c084] s).regs = s.regs ∧
    (execWords [0x1e22c084] s).pc = s.pc + 4#64 ∧ (execWords [0x1e22c084] s).status = s.status := by
  rw [effect_1e22c084]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e180404 (s : Arm64.State) :
    (execWords [0x6e180404] s).mem = s.mem ∧ (execWords [0x6e180404] s).regs = s.regs ∧
    (execWords [0x6e180404] s).pc = s.pc + 4#64 ∧ (execWords [0x6e180404] s).status = s.status := by
  rw [insert_effect]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e631843 (s : Arm64.State) :
    (execWords [0x1e631843] s).mem = s.mem ∧ (execWords [0x1e631843] s).regs = s.regs ∧
    (execWords [0x1e631843] s).pc = s.pc + 4#64 ∧ (execWords [0x1e631843] s).status = s.status := by
  rw [effect_1e631843]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4fc39084 (s : Arm64.State) :
    (execWords [0x4fc39084] s).mem = s.mem ∧ (execWords [0x4fc39084] s).regs = s.regs ∧
    (execWords [0x4fc39084] s).pc = s.pc + 4#64 ∧ (execWords [0x4fc39084] s).status = s.status := by
  rw [effect_4fc39084]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_e616884 (s : Arm64.State) :
    (execWords [0xe616884] s).mem = s.mem ∧ (execWords [0xe616884] s).regs = s.regs ∧
    (execWords [0xe616884] s).pc = s.pc + 4#64 ∧ (execWords [0xe616884] s).status = s.status := by
  rw [effect_e616884]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e610863 (s : Arm64.State) :
    (execWords [0x1e610863] s).mem = s.mem ∧ (execWords [0x1e610863] s).regs = s.regs ∧
    (execWords [0x1e610863] s).pc = s.pc + 4#64 ∧ (execWords [0x1e610863] s).status = s.status := by
  rw [effect_1e610863]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e624063 (s : Arm64.State) :
    (execWords [0x1e624063] s).mem = s.mem ∧ (execWords [0x1e624063] s).regs = s.regs ∧
    (execWords [0x1e624063] s).pc = s.pc + 4#64 ∧ (execWords [0x1e624063] s).status = s.status := by
  rw [effect_1e624063]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e231843 (s : Arm64.State) :
    (execWords [0x1e231843] s).mem = s.mem ∧ (execWords [0x1e231843] s).regs = s.regs ∧
    (execWords [0x1e231843] s).pc = s.pc + 4#64 ∧ (execWords [0x1e231843] s).status = s.status := by
  rw [effect_1e231843]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e230884 (s : Arm64.State) :
    (execWords [0x1e230884] s).mem = s.mem ∧ (execWords [0x1e230884] s).regs = s.regs ∧
    (execWords [0x1e230884] s).pc = s.pc + 4#64 ∧ (execWords [0x1e230884] s).status = s.status := by
  rw [effect_1e230884]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e230805 (s : Arm64.State) :
    (execWords [0x1e230805] s).mem = s.mem ∧ (execWords [0x1e230805] s).regs = s.regs ∧
    (execWords [0x1e230805] s).pc = s.pc + 4#64 ∧ (execWords [0x1e230805] s).status = s.status := by
  rw [effect_1e230805]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_1e230823 (s : Arm64.State) :
    (execWords [0x1e230823] s).mem = s.mem ∧ (execWords [0x1e230823] s).regs = s.regs ∧
    (execWords [0x1e230823] s).pc = s.pc + 4#64 ∧ (execWords [0x1e230823] s).status = s.status := by
  rw [effect_1e230823]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem ldrS (s : Arm64.State) (r v : BitVec 5) (hr : (r == 31#5) = false)
    (h : s.mem.canRead (s.regs.read r) 4 = true) :
    exec (.ldrSimd .S32 v (.PostIndex (.gpr r) 4#64)) s =
      ((s.writeReg64 (.gpr r) (s.regs.read r + 4#64)).writeVReg32 v (s.mem.read32 (s.regs.read r))).advancePC := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr r)) 4) then s.setStatus (.Exception "permission fault") else
    ((s.writeReg64 (.gpr r) (s.readReg64 (.gpr r) + 4#64)).writeVReg32 v (s.mem.read32 (s.readReg64 (.gpr r)))).advancePC) = _
  simp only [State.readReg64, hr, Bool.false_eq_true, ite_false, h, Bool.not_true]

private theorem load_bc404583 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 12) 4 = true) :
    execWords [0xbc404583] s = ((s.writeReg64 (.gpr 12) (s.regs.read 12 + 4#64)).writeVReg32 3
      (s.mem.read32 (s.regs.read 12))).advancePC := ldrS s 12 3 (by decide) h

private theorem read_load_bc404583 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 12) 4 = true) (j : BitVec 5) :
    (execWords [0xbc404583] s).readVReg128 j = if j = 3 then (s.mem.read32 (s.regs.read 12)).zeroExtend 128 else s.readVReg128 j := by
  rw [load_bc404583 s h, read_advance]; exact read_write _ _ _ _

private theorem frame_load_bc404583 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 12) 4 = true) :
    (execWords [0xbc404583] s).mem = s.mem ∧ (execWords [0xbc404583] s).regs = s.regs.write 12 (s.regs.read 12 + 4#64) ∧
    (execWords [0xbc404583] s).pc = s.pc+4#64 ∧ (execWords [0xbc404583] s).status = s.status := by
  rw [load_bc404583 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem load_bc404544 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 4 = true) :
    execWords [0xbc404544] s = ((s.writeReg64 (.gpr 10) (s.regs.read 10 + 4#64)).writeVReg32 4
      (s.mem.read32 (s.regs.read 10))).advancePC := ldrS s 10 4 (by decide) h

private theorem read_load_bc404544 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 4 = true) (j : BitVec 5) :
    (execWords [0xbc404544] s).readVReg128 j = if j = 4 then (s.mem.read32 (s.regs.read 10)).zeroExtend 128 else s.readVReg128 j := by
  rw [load_bc404544 s h, read_advance]; exact read_write _ _ _ _

private theorem frame_load_bc404544 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 4 = true) :
    (execWords [0xbc404544] s).mem = s.mem ∧ (execWords [0xbc404544] s).regs = s.regs.write 10 (s.regs.read 10 + 4#64) ∧
    (execWords [0xbc404544] s).pc = s.pc+4#64 ∧ (execWords [0xbc404544] s).status = s.status := by
  rw [load_bc404544 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem load_bc404543 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 4 = true) :
    execWords [0xbc404543] s = ((s.writeReg64 (.gpr 10) (s.regs.read 10 + 4#64)).writeVReg32 3
      (s.mem.read32 (s.regs.read 10))).advancePC := ldrS s 10 3 (by decide) h

private theorem read_load_bc404543 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 4 = true) (j : BitVec 5) :
    (execWords [0xbc404543] s).readVReg128 j = if j = 3 then (s.mem.read32 (s.regs.read 10)).zeroExtend 128 else s.readVReg128 j := by
  rw [load_bc404543 s h, read_advance]; exact read_write _ _ _ _

private theorem frame_load_bc404543 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 4 = true) :
    (execWords [0xbc404543] s).mem = s.mem ∧ (execWords [0xbc404543] s).regs = s.regs.write 10 (s.regs.read 10 + 4#64) ∧
    (execWords [0xbc404543] s).pc = s.pc+4#64 ∧ (execWords [0xbc404543] s).status = s.status := by
  rw [load_bc404543 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem load_bc404504 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 8) 4 = true) :
    execWords [0xbc404504] s = ((s.writeReg64 (.gpr 8) (s.regs.read 8 + 4#64)).writeVReg32 4
      (s.mem.read32 (s.regs.read 8))).advancePC := ldrS s 8 4 (by decide) h

private theorem read_load_bc404504 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 8) 4 = true) (j : BitVec 5) :
    (execWords [0xbc404504] s).readVReg128 j = if j = 4 then (s.mem.read32 (s.regs.read 8)).zeroExtend 128 else s.readVReg128 j := by
  rw [load_bc404504 s h, read_advance]; exact read_write _ _ _ _

private theorem frame_load_bc404504 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 8) 4 = true) :
    (execWords [0xbc404504] s).mem = s.mem ∧ (execWords [0xbc404504] s).regs = s.regs.write 8 (s.regs.read 8 + 4#64) ∧
    (execWords [0xbc404504] s).pc = s.pc+4#64 ∧ (execWords [0xbc404504] s).status = s.status := by
  rw [load_bc404504 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

def scalar64Body : List (BitVec 32) := [0xbc404583, 0x1e22c063, 0xbc404544, 0x1e22c084, 0x6e180404, 0x1e631843, 0x4fc39084, 0xe616884, 0x1e610863, 0x1e624063]

theorem scalar64_body_outputs (s : Arm64.State) (h1 : s.readVReg64 2 = 0x3ff0000000000000)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true) :
    let t := execWords scalar64Body s
    t.readVReg128 4 = scalar64XY (s.mem.read32 (s.regs.read 10)) (s.mem.read32 (s.regs.read 12)) (s.readVReg64 0) ∧
    t.readVReg32 3 = scalar64Z (s.mem.read32 (s.regs.read 12)) (s.readVReg64 1) := by
  have hm (t : Arm64.State) (h : t.mem.canRead (t.regs.read 12) 4 = true) := (frame_load_bc404583 t h).1
  have hg (t : Arm64.State) (h : t.mem.canRead (t.regs.read 12) 4 = true) := (frame_load_bc404583 t h).2.1
  simp (config := {decide := true}) only [scalar64Body, exec_cons, read_1e22c063, read_1e22c084, insert_read, read_1e631843, read_4fc39084, read_e616884, read_1e610863, read_1e624063, read_load_bc404583, read_load_bc404544, (fun t => (frame_1e22c063 t).1), (fun t => (frame_1e22c063 t).2.1),
    hm, hg, read_reg_write, scalar64XY, scalar64Z, State.readVReg64, State.readVReg32, trunc_extend64_64, trunc_extend32_64, hw, hx, ite_true, ite_false] at h1 ⊢
  rw [h1]; exact ⟨rfl,rfl⟩

theorem scalar64_body_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true) :
    let t := execWords scalar64Body s
    t.mem = s.mem ∧ t.regs = (s.regs.write 12 (s.regs.read 12+4#64)).write 10 (s.regs.read 10+4#64) ∧
    t.pc = s.pc+40#64 ∧ t.status = s.status := by
  have hw' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 12) 4 = true) := frame_load_bc404583 t h
  have hx' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 4 = true) := frame_load_bc404544 t h
  simp (config := {decide := true}) only [scalar64Body, exec_cons,
    (fun t h => (hw' t h).1), (fun t h => (hw' t h).2.1), (fun t h => (hw' t h).2.2.1), (fun t h => (hw' t h).2.2.2),
    (fun t h => (hx' t h).1), (fun t h => (hx' t h).2.1), (fun t h => (hx' t h).2.2.1), (fun t h => (hx' t h).2.2.2),
    (fun t => (frame_1e22c063 t).1), (fun t => (frame_1e22c063 t).2.1), (fun t => (frame_1e22c063 t).2.2.1), (fun t => (frame_1e22c063 t).2.2.2),
    (fun t => (frame_1e22c084 t).1), (fun t => (frame_1e22c084 t).2.1), (fun t => (frame_1e22c084 t).2.2.1), (fun t => (frame_1e22c084 t).2.2.2),
    (fun t => (frame_6e180404 t).1), (fun t => (frame_6e180404 t).2.1), (fun t => (frame_6e180404 t).2.2.1), (fun t => (frame_6e180404 t).2.2.2),
    (fun t => (frame_1e631843 t).1), (fun t => (frame_1e631843 t).2.1), (fun t => (frame_1e631843 t).2.2.1), (fun t => (frame_1e631843 t).2.2.2),
    (fun t => (frame_4fc39084 t).1), (fun t => (frame_4fc39084 t).2.1), (fun t => (frame_4fc39084 t).2.2.1), (fun t => (frame_4fc39084 t).2.2.2),
    (fun t => (frame_e616884 t).1), (fun t => (frame_e616884 t).2.1), (fun t => (frame_e616884 t).2.2.1), (fun t => (frame_e616884 t).2.2.2),
    (fun t => (frame_1e610863 t).1), (fun t => (frame_1e610863 t).2.1), (fun t => (frame_1e610863 t).2.2.1), (fun t => (frame_1e610863 t).2.2.2),
    (fun t => (frame_1e624063 t).1), (fun t => (frame_1e624063 t).2.1), (fun t => (frame_1e624063 t).2.2.1), (fun t => (frame_1e624063 t).2.2.2),
    read_reg_write, hw, hx, ite_false, BitVec.add_assoc, true_and, and_true]
  rfl

set_option linter.unusedSimpArgs false in
/-- Every prefix before the scalar stores preserves memory, status and
the sequential instruction address. -/
theorem scalar64_body_prefix_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 12) 4=true)
    (hx : s.mem.canRead (s.regs.read 10) 4=true) (j : Fin 11) :
    let t := execWords (scalar64Body.take j.val) s
    t.mem=s.mem ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) ∧ t.status=s.status := by
  dsimp only
  have hw' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 12) 4 = true) := frame_load_bc404583 t h
  have hx' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 4 = true) := frame_load_bc404544 t h
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 := by omega
  rcases J with J|J|J|J|J|J|J|J|J|J|J
  all_goals rw [J]
  all_goals simp (config := {decide := true}) only [scalar64Body, List.take_succ_cons, List.take_zero, exec_cons,
    (fun t h => (hw' t h).1), (fun t h => (hw' t h).2.1), (fun t h => (hw' t h).2.2.1), (fun t h => (hw' t h).2.2.2),
    (fun t h => (hx' t h).1), (fun t h => (hx' t h).2.1), (fun t h => (hx' t h).2.2.1), (fun t h => (hx' t h).2.2.2),
    (fun t => (frame_1e22c063 t).1), (fun t => (frame_1e22c063 t).2.1), (fun t => (frame_1e22c063 t).2.2.1), (fun t => (frame_1e22c063 t).2.2.2),
    (fun t => (frame_1e22c084 t).1), (fun t => (frame_1e22c084 t).2.1), (fun t => (frame_1e22c084 t).2.2.1), (fun t => (frame_1e22c084 t).2.2.2),
    (fun t => (frame_6e180404 t).1), (fun t => (frame_6e180404 t).2.1), (fun t => (frame_6e180404 t).2.2.1), (fun t => (frame_6e180404 t).2.2.2),
    (fun t => (frame_1e631843 t).1), (fun t => (frame_1e631843 t).2.1), (fun t => (frame_1e631843 t).2.2.1), (fun t => (frame_1e631843 t).2.2.2),
    (fun t => (frame_4fc39084 t).1), (fun t => (frame_4fc39084 t).2.1), (fun t => (frame_4fc39084 t).2.2.1), (fun t => (frame_4fc39084 t).2.2.2),
    (fun t => (frame_e616884 t).1), (fun t => (frame_e616884 t).2.1), (fun t => (frame_e616884 t).2.2.1), (fun t => (frame_e616884 t).2.2.2),
    (fun t => (frame_1e610863 t).1), (fun t => (frame_1e610863 t).2.1), (fun t => (frame_1e610863 t).2.2.1), (fun t => (frame_1e610863 t).2.2.2),
    (fun t => (frame_1e624063 t).1), (fun t => (frame_1e624063 t).2.1), (fun t => (frame_1e624063 t).2.2.1), (fun t => (frame_1e624063 t).2.2.2),
    read_reg_write, hw, hx, ite_false, BitVec.add_assoc, true_and, and_true]
  all_goals try rfl
  all_goals try (simp [execWords, BitVec.add_zero]; done)
  all_goals bv_omega

def scalar32Body : List (BitVec 32) := [0xbc404543, 0xbc404504, 0x1e231843, 0x1e230884, 0x1e230805, 0x1e230823]

theorem scalar32_body_outputs (s : Arm64.State) (h1 : s.readVReg32 2 = 0x3f800000)
    (hw : s.mem.canRead (s.regs.read 10) 4 = true) (hx : s.mem.canRead (s.regs.read 8) 4 = true) :
    let t := execWords scalar32Body s
    t.readVReg32 4 = StereoApprox.reciprocalProductOrdered false false (s.mem.read32 (s.regs.read 8)) (s.mem.read32 (s.regs.read 10)) ∧
    t.readVReg32 5 = StereoApprox.reciprocalProductOrdered false false (s.readVReg32 0) (s.mem.read32 (s.regs.read 10)) ∧
    t.readVReg32 3 = StereoApprox.reciprocalProductOrdered false false (s.readVReg32 1) (s.mem.read32 (s.regs.read 10)) := by
  have hm (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 4 = true) := (frame_load_bc404543 t h).1
  have hg (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 4 = true) := (frame_load_bc404543 t h).2.1
  simp (config := {decide := true}) only [scalar32Body, exec_cons, read_1e231843, read_1e230884, read_1e230805, read_1e230823, read_load_bc404543, read_load_bc404504,
    hm, hg, read_reg_write, State.readVReg32, trunc_extend32_64, hw, hx, ite_true, ite_false] at h1 ⊢
  rw [h1]; exact ⟨rfl,rfl,rfl⟩

theorem scalar32_body_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 4 = true) (hx : s.mem.canRead (s.regs.read 8) 4 = true) :
    let t := execWords scalar32Body s
    t.mem = s.mem ∧ t.regs = (s.regs.write 10 (s.regs.read 10+4#64)).write 8 (s.regs.read 8+4#64) ∧
    t.pc = s.pc+24#64 ∧ t.status = s.status := by
  have hw' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 4 = true) := frame_load_bc404543 t h
  have hx' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 8) 4 = true) := frame_load_bc404504 t h
  simp (config := {decide := true}) only [scalar32Body, exec_cons,
    (fun t h => (hw' t h).1), (fun t h => (hw' t h).2.1), (fun t h => (hw' t h).2.2.1), (fun t h => (hw' t h).2.2.2),
    (fun t h => (hx' t h).1), (fun t h => (hx' t h).2.1), (fun t h => (hx' t h).2.2.1), (fun t h => (hx' t h).2.2.2),
    (fun t => (frame_1e231843 t).1), (fun t => (frame_1e231843 t).2.1), (fun t => (frame_1e231843 t).2.2.1), (fun t => (frame_1e231843 t).2.2.2),
    (fun t => (frame_1e230884 t).1), (fun t => (frame_1e230884 t).2.1), (fun t => (frame_1e230884 t).2.2.1), (fun t => (frame_1e230884 t).2.2.2),
    (fun t => (frame_1e230805 t).1), (fun t => (frame_1e230805 t).2.1), (fun t => (frame_1e230805 t).2.2.1), (fun t => (frame_1e230805 t).2.2.2),
    (fun t => (frame_1e230823 t).1), (fun t => (frame_1e230823 t).2.1), (fun t => (frame_1e230823 t).2.2.1), (fun t => (frame_1e230823 t).2.2.2),
    read_reg_write, hw, hx, ite_false, BitVec.add_assoc, true_and, and_true]
  rfl

theorem scalar64_body_live_with_fallback (s : Arm64.State) (j : BitVec 5) (hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 13 ∨ j = 14)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true) :
    (execWords scalar64Body s).readVReg128 j = s.readVReg128 j := by
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [scalar64Body, exec_cons, read_1e22c063, read_1e22c084, insert_read, read_1e631843, read_4fc39084, read_e616884, read_1e610863, read_1e624063,
      read_load_bc404583, read_load_bc404544, (fun t => (frame_1e22c063 t).1), (fun t => (frame_1e22c063 t).2.1),
      (fun t h => (frame_load_bc404583 t h).1), (fun t h => (frame_load_bc404583 t h).2.1),
      read_reg_write, hw, hx, ite_false, ite_true]

theorem scalar64_body_live (s : Arm64.State) (j : BitVec 5) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true) :
    (execWords scalar64Body s).readVReg128 j = s.readVReg128 j :=
  scalar64_body_live_with_fallback s j (by rcases hj with h|h|h <;> simp [h]) hw hx

theorem scalar32_body_live (s : Arm64.State) (j : BitVec 5) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hw : s.mem.canRead (s.regs.read 10) 4 = true) (hx : s.mem.canRead (s.regs.read 8) 4 = true) :
    (execWords scalar32Body s).readVReg128 j = s.readVReg128 j := by
  rcases hj with rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [scalar32Body, exec_cons, read_1e231843, read_1e230884, read_1e230805, read_1e230823,
      read_load_bc404543, read_load_bc404504,
      (fun t h => (frame_load_bc404543 t h).1), (fun t h => (frame_load_bc404543 t h).2.1),
      read_reg_write, hw, hx, ite_false]

end StereoApprox.Row
