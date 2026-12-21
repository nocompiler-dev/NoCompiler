import RowLanes

/-! Decoded arithmetic subsequences of the measured vector row bodies.
LDR instructions are proved separately from these register effects. -/
namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def execWords (words : List (BitVec 32)) (s : Arm64.State) : Arm64.State :=
  words.foldl (fun t w => match Arm64.decode w with
    | some i => exec i t
    | none => t.setStatus (.Exception "decode failure")) s

theorem exec_cons (a b : BitVec 32) (ws : List (BitVec 32)) (s : Arm64.State) :
    execWords (a :: b :: ws) s = execWords (b :: ws) (execWords [a] s) := rfl

private theorem read_advance (s : Arm64.State) (r : BitVec 5) : s.advancePC.readVReg128 r = s.readVReg128 r := rfl
private theorem read_flags (s : Arm64.State) (r : BitVec 5) (f : BitVec 32) : (s.orFpsr f).readVReg128 r = s.readVReg128 r := rfl
private theorem read_write (s : Arm64.State) (r d : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 d v).readVReg128 r = if r = d then v else s.readVReg128 r := rfl

private theorem effect_e617864 (s : Arm64.State) : execWords [0xe617864] s =
    ((s.writeVReg128 4 (simdFpCvt64 false false 0 (s.readVReg128 3)).1).orFpsr (simdFpCvt64 false false (s.readVReg128 4) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_e617864 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0xe617864] s).readVReg128 r = if r = 4 then (simdFpCvt64 false false 0 (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_e617864, read_advance, read_flags, read_write]


private theorem effect_4e617863 (s : Arm64.State) : execWords [0x4e617863] s =
    ((s.writeVReg128 3 (simdFpCvt64 true false 0 (s.readVReg128 3)).1).orFpsr (simdFpCvt64 true false (s.readVReg128 3) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_4e617863 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e617863] s).readVReg128 r = if r = 3 then (simdFpCvt64 true false 0 (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_4e617863, read_advance, read_flags, read_write]


private theorem effect_6e64fc44 (s : Arm64.State) : execWords [0x6e64fc44] s =
    ((s.writeVReg128 4 (simdFpThreeSame true true 1#2 31#5 0 (s.readVReg128 2) (s.readVReg128 4)).1).orFpsr (simdFpThreeSame true true 1#2 31#5 (s.readVReg128 4) (s.readVReg128 2) (s.readVReg128 4)).2).advancePC := by rfl

private theorem read_6e64fc44 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e64fc44] s).readVReg128 r = if r = 4 then (simdFpThreeSame true true 1#2 31#5 0 (s.readVReg128 2) (s.readVReg128 4)).1 else s.readVReg128 r := by
  rw [effect_6e64fc44, read_advance, read_flags, read_write]


private theorem effect_6e63fc43 (s : Arm64.State) : execWords [0x6e63fc43] s =
    ((s.writeVReg128 3 (simdFpThreeSame true true 1#2 31#5 0 (s.readVReg128 2) (s.readVReg128 3)).1).orFpsr (simdFpThreeSame true true 1#2 31#5 (s.readVReg128 3) (s.readVReg128 2) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_6e63fc43 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e63fc43] s).readVReg128 r = if r = 3 then (simdFpThreeSame true true 1#2 31#5 0 (s.readVReg128 2) (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_6e63fc43, read_advance, read_flags, read_write]


private theorem effect_4fc19085 (s : Arm64.State) : execWords [0x4fc19085] s =
    ((s.writeVReg128 5 (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 1)).1).orFpsr (simdFpElem true true 0#2 2#2 (s.readVReg128 5) (s.readVReg128 4) (s.readVReg128 1)).2).advancePC := by rfl

private theorem read_4fc19085 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4fc19085] s).readVReg128 r = if r = 5 then (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 1)).1 else s.readVReg128 r := by
  rw [effect_4fc19085, read_advance, read_flags, read_write]


private theorem effect_e6168a7 (s : Arm64.State) : execWords [0xe6168a7] s =
    ((s.writeVReg128 7 (simdFpCvt64 false true 0 (s.readVReg128 5)).1).orFpsr (simdFpCvt64 false true (s.readVReg128 7) (s.readVReg128 5)).2).advancePC := by rfl

private theorem read_e6168a7 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0xe6168a7] s).readVReg128 r = if r = 7 then (simdFpCvt64 false true 0 (s.readVReg128 5)).1 else s.readVReg128 r := by
  rw [effect_e6168a7, read_advance, read_flags, read_write]


private theorem effect_e617a11 (s : Arm64.State) : execWords [0xe617a11] s =
    ((s.writeVReg128 17 (simdFpCvt64 false false 0 (s.readVReg128 16)).1).orFpsr (simdFpCvt64 false false (s.readVReg128 17) (s.readVReg128 16)).2).advancePC := by rfl

private theorem read_e617a11 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0xe617a11] s).readVReg128 r = if r = 17 then (simdFpCvt64 false false 0 (s.readVReg128 16)).1 else s.readVReg128 r := by
  rw [effect_e617a11, read_advance, read_flags, read_write]


private theorem effect_4fc19072 (s : Arm64.State) : execWords [0x4fc19072] s =
    ((s.writeVReg128 18 (simdFpElem true true 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 1)).1).orFpsr (simdFpElem true true 0#2 2#2 (s.readVReg128 18) (s.readVReg128 3) (s.readVReg128 1)).2).advancePC := by rfl

private theorem read_4fc19072 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4fc19072] s).readVReg128 r = if r = 18 then (simdFpElem true true 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 1)).1 else s.readVReg128 r := by
  rw [effect_4fc19072, read_advance, read_flags, read_write]


private theorem effect_4fc09093 (s : Arm64.State) : execWords [0x4fc09093] s =
    ((s.writeVReg128 19 (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 0)).1).orFpsr (simdFpElem true true 0#2 2#2 (s.readVReg128 19) (s.readVReg128 4) (s.readVReg128 0)).2).advancePC := by rfl

private theorem read_4fc09093 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4fc09093] s).readVReg128 r = if r = 19 then (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 0)).1 else s.readVReg128 r := by
  rw [effect_4fc09093, read_advance, read_flags, read_write]


private theorem effect_4e616a47 (s : Arm64.State) : execWords [0x4e616a47] s =
    ((s.writeVReg128 7 (simdFpCvt64 true true (s.readVReg128 7) (s.readVReg128 18)).1).orFpsr (simdFpCvt64 true true (s.readVReg128 7) (s.readVReg128 18)).2).advancePC := by rfl

private theorem read_4e616a47 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e616a47] s).readVReg128 r = if r = 7 then (simdFpCvt64 true true (s.readVReg128 7) (s.readVReg128 18)).1 else s.readVReg128 r := by
  rw [effect_4e616a47, read_advance, read_flags, read_write]


private theorem effect_e616a66 (s : Arm64.State) : execWords [0xe616a66] s =
    ((s.writeVReg128 6 (simdFpCvt64 false true 0 (s.readVReg128 19)).1).orFpsr (simdFpCvt64 false true (s.readVReg128 6) (s.readVReg128 19)).2).advancePC := by rfl

private theorem read_e616a66 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0xe616a66] s).readVReg128 r = if r = 6 then (simdFpCvt64 false true 0 (s.readVReg128 19)).1 else s.readVReg128 r := by
  rw [effect_e616a66, read_advance, read_flags, read_write]


private theorem effect_4e617a10 (s : Arm64.State) : execWords [0x4e617a10] s =
    ((s.writeVReg128 16 (simdFpCvt64 true false 0 (s.readVReg128 16)).1).orFpsr (simdFpCvt64 true false (s.readVReg128 16) (s.readVReg128 16)).2).advancePC := by rfl

private theorem read_4e617a10 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e617a10] s).readVReg128 r = if r = 16 then (simdFpCvt64 true false 0 (s.readVReg128 16)).1 else s.readVReg128 r := by
  rw [effect_4e617a10, read_advance, read_flags, read_write]


private theorem effect_6e71dc84 (s : Arm64.State) : execWords [0x6e71dc84] s =
    ((s.writeVReg128 4 (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 4) (s.readVReg128 17)).1).orFpsr (simdFpThreeSame true true 1#2 27#5 (s.readVReg128 4) (s.readVReg128 4) (s.readVReg128 17)).2).advancePC := by rfl

private theorem read_6e71dc84 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e71dc84] s).readVReg128 r = if r = 4 then (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 4) (s.readVReg128 17)).1 else s.readVReg128 r := by
  rw [effect_6e71dc84, read_advance, read_flags, read_write]


private theorem effect_4fc09071 (s : Arm64.State) : execWords [0x4fc09071] s =
    ((s.writeVReg128 17 (simdFpElem true true 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 0)).1).orFpsr (simdFpElem true true 0#2 2#2 (s.readVReg128 17) (s.readVReg128 3) (s.readVReg128 0)).2).advancePC := by rfl

private theorem read_4fc09071 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4fc09071] s).readVReg128 r = if r = 17 then (simdFpElem true true 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 0)).1 else s.readVReg128 r := by
  rw [effect_4fc09071, read_advance, read_flags, read_write]


private theorem effect_4e616a26 (s : Arm64.State) : execWords [0x4e616a26] s =
    ((s.writeVReg128 6 (simdFpCvt64 true true (s.readVReg128 6) (s.readVReg128 17)).1).orFpsr (simdFpCvt64 true true (s.readVReg128 6) (s.readVReg128 17)).2).advancePC := by rfl

private theorem read_4e616a26 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e616a26] s).readVReg128 r = if r = 6 then (simdFpCvt64 true true (s.readVReg128 6) (s.readVReg128 17)).1 else s.readVReg128 r := by
  rw [effect_4e616a26, read_advance, read_flags, read_write]


private theorem effect_e616885 (s : Arm64.State) : execWords [0xe616885] s =
    ((s.writeVReg128 5 (simdFpCvt64 false true 0 (s.readVReg128 4)).1).orFpsr (simdFpCvt64 false true (s.readVReg128 5) (s.readVReg128 4)).2).advancePC := by rfl

private theorem read_e616885 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0xe616885] s).readVReg128 r = if r = 5 then (simdFpCvt64 false true 0 (s.readVReg128 4)).1 else s.readVReg128 r := by
  rw [effect_e616885, read_advance, read_flags, read_write]


private theorem effect_6e70dc63 (s : Arm64.State) : execWords [0x6e70dc63] s =
    ((s.writeVReg128 3 (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 3) (s.readVReg128 16)).1).orFpsr (simdFpThreeSame true true 1#2 27#5 (s.readVReg128 3) (s.readVReg128 3) (s.readVReg128 16)).2).advancePC := by rfl

private theorem read_6e70dc63 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e70dc63] s).readVReg128 r = if r = 3 then (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 3) (s.readVReg128 16)).1 else s.readVReg128 r := by
  rw [effect_6e70dc63, read_advance, read_flags, read_write]


private theorem effect_4e616865 (s : Arm64.State) : execWords [0x4e616865] s =
    ((s.writeVReg128 5 (simdFpCvt64 true true (s.readVReg128 5) (s.readVReg128 3)).1).orFpsr (simdFpCvt64 true true (s.readVReg128 5) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_4e616865 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e616865] s).readVReg128 r = if r = 5 then (simdFpCvt64 true true (s.readVReg128 5) (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_4e616865, read_advance, read_flags, read_write]


private theorem effect_6e23fc43 (s : Arm64.State) : execWords [0x6e23fc43] s =
    ((s.writeVReg128 3 (simdFpThreeSame true true 0#2 31#5 0 (s.readVReg128 2) (s.readVReg128 3)).1).orFpsr (simdFpThreeSame true true 0#2 31#5 (s.readVReg128 3) (s.readVReg128 2) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_6e23fc43 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e23fc43] s).readVReg128 r = if r = 3 then (simdFpThreeSame true true 0#2 31#5 0 (s.readVReg128 2) (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_6e23fc43, read_advance, read_flags, read_write]


private theorem effect_4f819067 (s : Arm64.State) : execWords [0x4f819067] s =
    ((s.writeVReg128 7 (simdFpElem true false 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 1)).1).orFpsr (simdFpElem true false 0#2 2#2 (s.readVReg128 7) (s.readVReg128 3) (s.readVReg128 1)).2).advancePC := by rfl

private theorem read_4f819067 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4f819067] s).readVReg128 r = if r = 7 then (simdFpElem true false 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 1)).1 else s.readVReg128 r := by
  rw [effect_4f819067, read_advance, read_flags, read_write]


private theorem effect_4f809066 (s : Arm64.State) : execWords [0x4f809066] s =
    ((s.writeVReg128 6 (simdFpElem true false 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 0)).1).orFpsr (simdFpElem true false 0#2 2#2 (s.readVReg128 6) (s.readVReg128 3) (s.readVReg128 0)).2).advancePC := by rfl

private theorem read_4f809066 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4f809066] s).readVReg128 r = if r = 6 then (simdFpElem true false 0#2 2#2 0 (s.readVReg128 3) (s.readVReg128 0)).1 else s.readVReg128 r := by
  rw [effect_4f809066, read_advance, read_flags, read_write]


private theorem effect_6e23dc85 (s : Arm64.State) : execWords [0x6e23dc85] s =
    ((s.writeVReg128 5 (simdFpThreeSame true true 0#2 27#5 0 (s.readVReg128 4) (s.readVReg128 3)).1).orFpsr (simdFpThreeSame true true 0#2 27#5 (s.readVReg128 5) (s.readVReg128 4) (s.readVReg128 3)).2).advancePC := by rfl

private theorem read_6e23dc85 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e23dc85] s).readVReg128 r = if r = 5 then (simdFpThreeSame true true 0#2 27#5 0 (s.readVReg128 4) (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_6e23dc85, read_advance, read_flags, read_write]


private theorem frame_e617864 (s : Arm64.State) :
    (execWords [0xe617864] s).mem = s.mem ∧ (execWords [0xe617864] s).regs = s.regs ∧
    (execWords [0xe617864] s).pc = s.pc + 4#64 ∧ (execWords [0xe617864] s).status = s.status := by
  rw [effect_e617864]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4e617863 (s : Arm64.State) :
    (execWords [0x4e617863] s).mem = s.mem ∧ (execWords [0x4e617863] s).regs = s.regs ∧
    (execWords [0x4e617863] s).pc = s.pc + 4#64 ∧ (execWords [0x4e617863] s).status = s.status := by
  rw [effect_4e617863]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e64fc44 (s : Arm64.State) :
    (execWords [0x6e64fc44] s).mem = s.mem ∧ (execWords [0x6e64fc44] s).regs = s.regs ∧
    (execWords [0x6e64fc44] s).pc = s.pc + 4#64 ∧ (execWords [0x6e64fc44] s).status = s.status := by
  rw [effect_6e64fc44]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e63fc43 (s : Arm64.State) :
    (execWords [0x6e63fc43] s).mem = s.mem ∧ (execWords [0x6e63fc43] s).regs = s.regs ∧
    (execWords [0x6e63fc43] s).pc = s.pc + 4#64 ∧ (execWords [0x6e63fc43] s).status = s.status := by
  rw [effect_6e63fc43]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4fc19085 (s : Arm64.State) :
    (execWords [0x4fc19085] s).mem = s.mem ∧ (execWords [0x4fc19085] s).regs = s.regs ∧
    (execWords [0x4fc19085] s).pc = s.pc + 4#64 ∧ (execWords [0x4fc19085] s).status = s.status := by
  rw [effect_4fc19085]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_e6168a7 (s : Arm64.State) :
    (execWords [0xe6168a7] s).mem = s.mem ∧ (execWords [0xe6168a7] s).regs = s.regs ∧
    (execWords [0xe6168a7] s).pc = s.pc + 4#64 ∧ (execWords [0xe6168a7] s).status = s.status := by
  rw [effect_e6168a7]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_e617a11 (s : Arm64.State) :
    (execWords [0xe617a11] s).mem = s.mem ∧ (execWords [0xe617a11] s).regs = s.regs ∧
    (execWords [0xe617a11] s).pc = s.pc + 4#64 ∧ (execWords [0xe617a11] s).status = s.status := by
  rw [effect_e617a11]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4fc19072 (s : Arm64.State) :
    (execWords [0x4fc19072] s).mem = s.mem ∧ (execWords [0x4fc19072] s).regs = s.regs ∧
    (execWords [0x4fc19072] s).pc = s.pc + 4#64 ∧ (execWords [0x4fc19072] s).status = s.status := by
  rw [effect_4fc19072]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4fc09093 (s : Arm64.State) :
    (execWords [0x4fc09093] s).mem = s.mem ∧ (execWords [0x4fc09093] s).regs = s.regs ∧
    (execWords [0x4fc09093] s).pc = s.pc + 4#64 ∧ (execWords [0x4fc09093] s).status = s.status := by
  rw [effect_4fc09093]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4e616a47 (s : Arm64.State) :
    (execWords [0x4e616a47] s).mem = s.mem ∧ (execWords [0x4e616a47] s).regs = s.regs ∧
    (execWords [0x4e616a47] s).pc = s.pc + 4#64 ∧ (execWords [0x4e616a47] s).status = s.status := by
  rw [effect_4e616a47]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_e616a66 (s : Arm64.State) :
    (execWords [0xe616a66] s).mem = s.mem ∧ (execWords [0xe616a66] s).regs = s.regs ∧
    (execWords [0xe616a66] s).pc = s.pc + 4#64 ∧ (execWords [0xe616a66] s).status = s.status := by
  rw [effect_e616a66]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4e617a10 (s : Arm64.State) :
    (execWords [0x4e617a10] s).mem = s.mem ∧ (execWords [0x4e617a10] s).regs = s.regs ∧
    (execWords [0x4e617a10] s).pc = s.pc + 4#64 ∧ (execWords [0x4e617a10] s).status = s.status := by
  rw [effect_4e617a10]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e71dc84 (s : Arm64.State) :
    (execWords [0x6e71dc84] s).mem = s.mem ∧ (execWords [0x6e71dc84] s).regs = s.regs ∧
    (execWords [0x6e71dc84] s).pc = s.pc + 4#64 ∧ (execWords [0x6e71dc84] s).status = s.status := by
  rw [effect_6e71dc84]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4fc09071 (s : Arm64.State) :
    (execWords [0x4fc09071] s).mem = s.mem ∧ (execWords [0x4fc09071] s).regs = s.regs ∧
    (execWords [0x4fc09071] s).pc = s.pc + 4#64 ∧ (execWords [0x4fc09071] s).status = s.status := by
  rw [effect_4fc09071]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4e616a26 (s : Arm64.State) :
    (execWords [0x4e616a26] s).mem = s.mem ∧ (execWords [0x4e616a26] s).regs = s.regs ∧
    (execWords [0x4e616a26] s).pc = s.pc + 4#64 ∧ (execWords [0x4e616a26] s).status = s.status := by
  rw [effect_4e616a26]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_e616885 (s : Arm64.State) :
    (execWords [0xe616885] s).mem = s.mem ∧ (execWords [0xe616885] s).regs = s.regs ∧
    (execWords [0xe616885] s).pc = s.pc + 4#64 ∧ (execWords [0xe616885] s).status = s.status := by
  rw [effect_e616885]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e70dc63 (s : Arm64.State) :
    (execWords [0x6e70dc63] s).mem = s.mem ∧ (execWords [0x6e70dc63] s).regs = s.regs ∧
    (execWords [0x6e70dc63] s).pc = s.pc + 4#64 ∧ (execWords [0x6e70dc63] s).status = s.status := by
  rw [effect_6e70dc63]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4e616865 (s : Arm64.State) :
    (execWords [0x4e616865] s).mem = s.mem ∧ (execWords [0x4e616865] s).regs = s.regs ∧
    (execWords [0x4e616865] s).pc = s.pc + 4#64 ∧ (execWords [0x4e616865] s).status = s.status := by
  rw [effect_4e616865]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e23fc43 (s : Arm64.State) :
    (execWords [0x6e23fc43] s).mem = s.mem ∧ (execWords [0x6e23fc43] s).regs = s.regs ∧
    (execWords [0x6e23fc43] s).pc = s.pc + 4#64 ∧ (execWords [0x6e23fc43] s).status = s.status := by
  rw [effect_6e23fc43]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4f819067 (s : Arm64.State) :
    (execWords [0x4f819067] s).mem = s.mem ∧ (execWords [0x4f819067] s).regs = s.regs ∧
    (execWords [0x4f819067] s).pc = s.pc + 4#64 ∧ (execWords [0x4f819067] s).status = s.status := by
  rw [effect_4f819067]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_4f809066 (s : Arm64.State) :
    (execWords [0x4f809066] s).mem = s.mem ∧ (execWords [0x4f809066] s).regs = s.regs ∧
    (execWords [0x4f809066] s).pc = s.pc + 4#64 ∧ (execWords [0x4f809066] s).status = s.status := by
  rw [effect_4f809066]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem frame_6e23dc85 (s : Arm64.State) :
    (execWords [0x6e23dc85] s).mem = s.mem ∧ (execWords [0x6e23dc85] s).regs = s.regs ∧
    (execWords [0x6e23dc85] s).pc = s.pc + 4#64 ∧ (execWords [0x6e23dc85] s).status = s.status := by
  rw [effect_6e23dc85]; exact ⟨rfl,rfl,rfl,rfl⟩

def vector64Arithmetic : List (BitVec 32) := [0xe617864, 0x4e617863, 0x6e64fc44, 0x6e63fc43, 0x4fc19085, 0xe6168a7, 0xe617a11, 0x4fc19072, 0x4fc09093, 0x4e616a47, 0xe616a66, 0x4e617a10, 0x6e71dc84, 0x4fc09071, 0x4e616a26, 0xe616885, 0x6e70dc63, 0x4e616865]

def vector32Arithmetic : List (BitVec 32) := [0x6e23fc43, 0x4f819067, 0x4f809066, 0x6e23dc85]

/-- Under the measured vector setup (v2 contains replicated 1.0), the
actual decoded arithmetic leaves its XYZ vectors in v5, v6 and v7. The
input X vector is preloaded in v16, W in v3, Y in v0 and Z in v1. -/
theorem vector64_outputs (s : Arm64.State)
    (h1 : s.readVReg128 2 = 0x3ff00000000000003ff0000000000000) :
    let t := execWords vector64Arithmetic s
    let v := coordinates64 (s.readVReg128 16) (s.readVReg128 3) (s.readVReg128 0) (s.readVReg128 1)
    t.readVReg128 5 = v.1 ∧ t.readVReg128 6 = v.2.1 ∧ t.readVReg128 7 = v.2.2 := by
  simp (config := { decide := true }) only [vector64Arithmetic, exec_cons, read_e617864, read_4e617863, read_6e64fc44, read_6e63fc43, read_4fc19085, read_e6168a7, read_e617a11, read_4fc19072, read_4fc09093, read_4e616a47, read_e616a66, read_4e617a10, read_6e71dc84, read_4fc09071, read_4e616a26, read_e616885, read_6e70dc63, read_4e616865,
    coordinates64, h1, ite_true, ite_false]

/-- FP32 arithmetic uses v4 for X and v3 for W. -/
theorem vector32_outputs (s : Arm64.State)
    (h1 : s.readVReg128 2 = 0x3f8000003f8000003f8000003f800000) :
    let t := execWords vector32Arithmetic s
    let v := coordinates32 (s.readVReg128 4) (s.readVReg128 3) (s.readVReg128 0) (s.readVReg128 1)
    t.readVReg128 5 = v.1 ∧ t.readVReg128 6 = v.2.1 ∧ t.readVReg128 7 = v.2.2 := by
  simp (config := { decide := true }) only [vector32Arithmetic, exec_cons, read_6e23fc43, read_4f819067, read_4f809066, read_6e23dc85,
    coordinates32, h1, ite_true, ite_false]

/-- The measured Q loads use a 16-byte post-index and leave other state untouched. -/
private theorem ldrQ (s : Arm64.State) (r v : BitVec 5) (hr : (r == 31#5) = false)
    (h : s.mem.canRead (s.regs.read r) 16 = true) :
    exec (.ldrSimd .Q128 v (.PostIndex (.gpr r) 16#64)) s =
      ((s.writeReg64 (.gpr r) (s.regs.read r + 16#64)).writeVReg128 v (s.mem.read128 (s.regs.read r))).advancePC := by
  change (if !(s.mem.canRead (s.readReg64 (.gpr r)) 16) then s.setStatus (.Exception "permission fault") else
    ((s.writeReg64 (.gpr r) (s.readReg64 (.gpr r) + 16#64)).writeVReg128 v (s.mem.read128 (s.readReg64 (.gpr r)))).advancePC) = _
  simp only [State.readReg64, hr, Bool.false_eq_true, ite_false, h, Bool.not_true]

theorem load_3cc10543 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 16 = true) :
    execWords [0x3cc10543] s = ((s.writeReg64 (.gpr 10) (s.regs.read 10 + 16#64)).writeVReg128 3
      (s.mem.read128 (s.regs.read 10))).advancePC := by
  exact ldrQ s 10 3 (by decide) h

private theorem load_read_3cc10543 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 16 = true) (j : BitVec 5) :
    (execWords [0x3cc10543] s).readVReg128 j = if j = 3 then s.mem.read128 (s.regs.read 10) else s.readVReg128 j := by
  rw [load_3cc10543 s h, read_advance, read_write]; rfl

private theorem load_frame_3cc10543 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 16 = true) :
    (execWords [0x3cc10543] s).mem = s.mem ∧ (execWords [0x3cc10543] s).regs = s.regs.write 10 (s.regs.read 10 + 16#64) ∧
    (execWords [0x3cc10543] s).pc = s.pc+4#64 ∧ (execWords [0x3cc10543] s).status = s.status := by
  rw [load_3cc10543 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

theorem load_3cc10570 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 16 = true) :
    execWords [0x3cc10570] s = ((s.writeReg64 (.gpr 11) (s.regs.read 11 + 16#64)).writeVReg128 16
      (s.mem.read128 (s.regs.read 11))).advancePC := by
  exact ldrQ s 11 16 (by decide) h

private theorem load_read_3cc10570 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 16 = true) (j : BitVec 5) :
    (execWords [0x3cc10570] s).readVReg128 j = if j = 16 then s.mem.read128 (s.regs.read 11) else s.readVReg128 j := by
  rw [load_3cc10570 s h, read_advance, read_write]; rfl

private theorem load_frame_3cc10570 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 16 = true) :
    (execWords [0x3cc10570] s).mem = s.mem ∧ (execWords [0x3cc10570] s).regs = s.regs.write 11 (s.regs.read 11 + 16#64) ∧
    (execWords [0x3cc10570] s).pc = s.pc+4#64 ∧ (execWords [0x3cc10570] s).status = s.status := by
  rw [load_3cc10570 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

theorem load_3cc10564 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 16 = true) :
    execWords [0x3cc10564] s = ((s.writeReg64 (.gpr 11) (s.regs.read 11 + 16#64)).writeVReg128 4
      (s.mem.read128 (s.regs.read 11))).advancePC := by
  exact ldrQ s 11 4 (by decide) h

private theorem load_read_3cc10564 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 16 = true) (j : BitVec 5) :
    (execWords [0x3cc10564] s).readVReg128 j = if j = 4 then s.mem.read128 (s.regs.read 11) else s.readVReg128 j := by
  rw [load_3cc10564 s h, read_advance, read_write]; rfl

private theorem load_frame_3cc10564 (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 16 = true) :
    (execWords [0x3cc10564] s).mem = s.mem ∧ (execWords [0x3cc10564] s).regs = s.regs.write 11 (s.regs.read 11 + 16#64) ∧
    (execWords [0x3cc10564] s).pc = s.pc+4#64 ∧ (execWords [0x3cc10564] s).status = s.status := by
  rw [load_3cc10564 s h]; exact ⟨rfl,rfl,rfl,rfl⟩

private theorem read_reg_write (f : RegFile) (r d : BitVec 5) (v : BitVec 64) :
    (f.write d v).read r = if r = d then v else f.read r := rfl

/-- Actual vector body words through the final FMUL/FCVTN2, before ST3. -/
def vector64Body : List (BitVec 32) := [0x3cc10543, 0xe617864, 0x4e617863, 0x6e64fc44, 0x6e63fc43, 0x4fc19085, 0xe6168a7, 0x3cc10570, 0xe617a11, 0x4fc19072, 0x4fc09093, 0x4e616a47, 0xe616a66, 0x4e617a10, 0x6e71dc84, 0x4fc09071, 0x4e616a26, 0xe616885, 0x6e70dc63, 0x4e616865]

theorem vector64_body_outputs (s : Arm64.State)
    (h1 : s.readVReg128 2 = 0x3ff00000000000003ff0000000000000)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    let t := execWords vector64Body s
    let v := coordinates64 (s.mem.read128 (s.regs.read 11)) (s.mem.read128 (s.regs.read 10))
      (s.readVReg128 0) (s.readVReg128 1)
    t.readVReg128 5 = v.1 ∧ t.readVReg128 6 = v.2.1 ∧ t.readVReg128 7 = v.2.2 := by
  have hm (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := (load_frame_3cc10543 t h).1
  have hg (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := (load_frame_3cc10543 t h).2.1
  simp (config := { decide := true }) only [vector64Body, exec_cons, read_e617864, read_4e617863, read_6e64fc44, read_6e63fc43, read_4fc19085, read_e6168a7, read_e617a11, read_4fc19072, read_4fc09093, read_4e616a47, read_e616a66, read_4e617a10, read_6e71dc84, read_4fc09071, read_4e616a26, read_e616885, read_6e70dc63, read_4e616865,
    load_read_3cc10543, load_read_3cc10570, (fun t => (frame_e617864 t).1), (fun t => (frame_e617864 t).2.1), (fun t => (frame_4e617863 t).1), (fun t => (frame_4e617863 t).2.1), (fun t => (frame_6e64fc44 t).1), (fun t => (frame_6e64fc44 t).2.1), (fun t => (frame_6e63fc43 t).1), (fun t => (frame_6e63fc43 t).2.1), (fun t => (frame_4fc19085 t).1), (fun t => (frame_4fc19085 t).2.1), (fun t => (frame_e6168a7 t).1), (fun t => (frame_e6168a7 t).2.1),
    hm, hg, read_reg_write, coordinates64, h1, hw, hx, ite_true, ite_false]

/-- Actual vector body words through the final FMUL/FCVTN2, before ST3. -/
def vector32Body : List (BitVec 32) := [0x3cc10543, 0x6e23fc43, 0x3cc10564, 0x4f819067, 0x4f809066, 0x6e23dc85]

theorem vector32_body_outputs (s : Arm64.State)
    (h1 : s.readVReg128 2 = 0x3f8000003f8000003f8000003f800000)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    let t := execWords vector32Body s
    let v := coordinates32 (s.mem.read128 (s.regs.read 11)) (s.mem.read128 (s.regs.read 10))
      (s.readVReg128 0) (s.readVReg128 1)
    t.readVReg128 5 = v.1 ∧ t.readVReg128 6 = v.2.1 ∧ t.readVReg128 7 = v.2.2 := by
  have hm (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := (load_frame_3cc10543 t h).1
  have hg (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := (load_frame_3cc10543 t h).2.1
  simp (config := { decide := true }) only [vector32Body, exec_cons, read_6e23fc43, read_4f819067, read_4f809066, read_6e23dc85,
    load_read_3cc10543, load_read_3cc10564, (fun t => (frame_6e23fc43 t).1), (fun t => (frame_6e23fc43 t).2.1),
    hm, hg, read_reg_write, coordinates32, h1, hw, hx, ite_true, ite_false]

/-- The decoded body performs only two input loads before the XYZ store. -/
theorem vector64_body_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    let t := execWords vector64Body s
    t.mem = s.mem ∧ t.regs = (s.regs.write 10 (s.regs.read 10+16#64)).write 11 (s.regs.read 11+16#64) ∧
    t.pc = s.pc + 80#64 ∧ t.status = s.status := by
  have hw' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := load_frame_3cc10543 t h
  have hx' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 11) 16 = true) := load_frame_3cc10570 t h
  simp (config := {decide := true}) only [vector64Body, exec_cons,
    (fun t h => (hw' t h).1), (fun t h => (hw' t h).2.1), (fun t h => (hw' t h).2.2.1), (fun t h => (hw' t h).2.2.2),
    (fun t h => (hx' t h).1), (fun t h => (hx' t h).2.1), (fun t h => (hx' t h).2.2.1), (fun t h => (hx' t h).2.2.2),
    (fun t => (frame_e617864 t).1), (fun t => (frame_e617864 t).2.1), (fun t => (frame_e617864 t).2.2.1), (fun t => (frame_e617864 t).2.2.2),
    (fun t => (frame_4e617863 t).1), (fun t => (frame_4e617863 t).2.1), (fun t => (frame_4e617863 t).2.2.1), (fun t => (frame_4e617863 t).2.2.2),
    (fun t => (frame_6e64fc44 t).1), (fun t => (frame_6e64fc44 t).2.1), (fun t => (frame_6e64fc44 t).2.2.1), (fun t => (frame_6e64fc44 t).2.2.2),
    (fun t => (frame_6e63fc43 t).1), (fun t => (frame_6e63fc43 t).2.1), (fun t => (frame_6e63fc43 t).2.2.1), (fun t => (frame_6e63fc43 t).2.2.2),
    (fun t => (frame_4fc19085 t).1), (fun t => (frame_4fc19085 t).2.1), (fun t => (frame_4fc19085 t).2.2.1), (fun t => (frame_4fc19085 t).2.2.2),
    (fun t => (frame_e6168a7 t).1), (fun t => (frame_e6168a7 t).2.1), (fun t => (frame_e6168a7 t).2.2.1), (fun t => (frame_e6168a7 t).2.2.2),
    (fun t => (frame_e617a11 t).1), (fun t => (frame_e617a11 t).2.1), (fun t => (frame_e617a11 t).2.2.1), (fun t => (frame_e617a11 t).2.2.2),
    (fun t => (frame_4fc19072 t).1), (fun t => (frame_4fc19072 t).2.1), (fun t => (frame_4fc19072 t).2.2.1), (fun t => (frame_4fc19072 t).2.2.2),
    (fun t => (frame_4fc09093 t).1), (fun t => (frame_4fc09093 t).2.1), (fun t => (frame_4fc09093 t).2.2.1), (fun t => (frame_4fc09093 t).2.2.2),
    (fun t => (frame_4e616a47 t).1), (fun t => (frame_4e616a47 t).2.1), (fun t => (frame_4e616a47 t).2.2.1), (fun t => (frame_4e616a47 t).2.2.2),
    (fun t => (frame_e616a66 t).1), (fun t => (frame_e616a66 t).2.1), (fun t => (frame_e616a66 t).2.2.1), (fun t => (frame_e616a66 t).2.2.2),
    (fun t => (frame_4e617a10 t).1), (fun t => (frame_4e617a10 t).2.1), (fun t => (frame_4e617a10 t).2.2.1), (fun t => (frame_4e617a10 t).2.2.2),
    (fun t => (frame_6e71dc84 t).1), (fun t => (frame_6e71dc84 t).2.1), (fun t => (frame_6e71dc84 t).2.2.1), (fun t => (frame_6e71dc84 t).2.2.2),
    (fun t => (frame_4fc09071 t).1), (fun t => (frame_4fc09071 t).2.1), (fun t => (frame_4fc09071 t).2.2.1), (fun t => (frame_4fc09071 t).2.2.2),
    (fun t => (frame_4e616a26 t).1), (fun t => (frame_4e616a26 t).2.1), (fun t => (frame_4e616a26 t).2.2.1), (fun t => (frame_4e616a26 t).2.2.2),
    (fun t => (frame_e616885 t).1), (fun t => (frame_e616885 t).2.1), (fun t => (frame_e616885 t).2.2.1), (fun t => (frame_e616885 t).2.2.2),
    (fun t => (frame_6e70dc63 t).1), (fun t => (frame_6e70dc63 t).2.1), (fun t => (frame_6e70dc63 t).2.2.1), (fun t => (frame_6e70dc63 t).2.2.2),
    (fun t => (frame_4e616865 t).1), (fun t => (frame_4e616865 t).2.1), (fun t => (frame_4e616865 t).2.2.1), (fun t => (frame_4e616865 t).2.2.2),
    read_reg_write, hw, hx, ite_false, BitVec.add_assoc, true_and, and_true]
  rfl

set_option linter.unusedSimpArgs false in
/-- Every straight-line prefix before the interleaved vector store retains
memory, running status and the sequential instruction address. -/
theorem vector64_body_prefix_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true) (j : Fin 21) :
    let t := execWords (vector64Body.take j.val) s
    t.mem=s.mem ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) ∧ t.status=s.status := by
  dsimp only
  have hw' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := load_frame_3cc10543 t h
  have hx' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 11) 16 = true) := load_frame_3cc10570 t h
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 ∨ j.val=15 ∨ j.val=16 ∨ j.val=17 ∨ j.val=18 ∨ j.val=19 ∨ j.val=20 := by omega
  rcases J with J|J|J|J|J|J|J|J|J|J|J|J|J|J|J|J|J|J|J|J|J
  all_goals rw [J]
  all_goals simp (config := {decide := true}) only [vector64Body, List.take_succ_cons, List.take_zero, exec_cons,
    (fun t h => (hw' t h).1), (fun t h => (hw' t h).2.1), (fun t h => (hw' t h).2.2.1), (fun t h => (hw' t h).2.2.2),
    (fun t h => (hx' t h).1), (fun t h => (hx' t h).2.1), (fun t h => (hx' t h).2.2.1), (fun t h => (hx' t h).2.2.2),
    (fun t => (frame_e617864 t).1), (fun t => (frame_e617864 t).2.1), (fun t => (frame_e617864 t).2.2.1), (fun t => (frame_e617864 t).2.2.2),
    (fun t => (frame_4e617863 t).1), (fun t => (frame_4e617863 t).2.1), (fun t => (frame_4e617863 t).2.2.1), (fun t => (frame_4e617863 t).2.2.2),
    (fun t => (frame_6e64fc44 t).1), (fun t => (frame_6e64fc44 t).2.1), (fun t => (frame_6e64fc44 t).2.2.1), (fun t => (frame_6e64fc44 t).2.2.2),
    (fun t => (frame_6e63fc43 t).1), (fun t => (frame_6e63fc43 t).2.1), (fun t => (frame_6e63fc43 t).2.2.1), (fun t => (frame_6e63fc43 t).2.2.2),
    (fun t => (frame_4fc19085 t).1), (fun t => (frame_4fc19085 t).2.1), (fun t => (frame_4fc19085 t).2.2.1), (fun t => (frame_4fc19085 t).2.2.2),
    (fun t => (frame_e6168a7 t).1), (fun t => (frame_e6168a7 t).2.1), (fun t => (frame_e6168a7 t).2.2.1), (fun t => (frame_e6168a7 t).2.2.2),
    (fun t => (frame_e617a11 t).1), (fun t => (frame_e617a11 t).2.1), (fun t => (frame_e617a11 t).2.2.1), (fun t => (frame_e617a11 t).2.2.2),
    (fun t => (frame_4fc19072 t).1), (fun t => (frame_4fc19072 t).2.1), (fun t => (frame_4fc19072 t).2.2.1), (fun t => (frame_4fc19072 t).2.2.2),
    (fun t => (frame_4fc09093 t).1), (fun t => (frame_4fc09093 t).2.1), (fun t => (frame_4fc09093 t).2.2.1), (fun t => (frame_4fc09093 t).2.2.2),
    (fun t => (frame_4e616a47 t).1), (fun t => (frame_4e616a47 t).2.1), (fun t => (frame_4e616a47 t).2.2.1), (fun t => (frame_4e616a47 t).2.2.2),
    (fun t => (frame_e616a66 t).1), (fun t => (frame_e616a66 t).2.1), (fun t => (frame_e616a66 t).2.2.1), (fun t => (frame_e616a66 t).2.2.2),
    (fun t => (frame_4e617a10 t).1), (fun t => (frame_4e617a10 t).2.1), (fun t => (frame_4e617a10 t).2.2.1), (fun t => (frame_4e617a10 t).2.2.2),
    (fun t => (frame_6e71dc84 t).1), (fun t => (frame_6e71dc84 t).2.1), (fun t => (frame_6e71dc84 t).2.2.1), (fun t => (frame_6e71dc84 t).2.2.2),
    (fun t => (frame_4fc09071 t).1), (fun t => (frame_4fc09071 t).2.1), (fun t => (frame_4fc09071 t).2.2.1), (fun t => (frame_4fc09071 t).2.2.2),
    (fun t => (frame_4e616a26 t).1), (fun t => (frame_4e616a26 t).2.1), (fun t => (frame_4e616a26 t).2.2.1), (fun t => (frame_4e616a26 t).2.2.2),
    (fun t => (frame_e616885 t).1), (fun t => (frame_e616885 t).2.1), (fun t => (frame_e616885 t).2.2.1), (fun t => (frame_e616885 t).2.2.2),
    (fun t => (frame_6e70dc63 t).1), (fun t => (frame_6e70dc63 t).2.1), (fun t => (frame_6e70dc63 t).2.2.1), (fun t => (frame_6e70dc63 t).2.2.2),
    (fun t => (frame_4e616865 t).1), (fun t => (frame_4e616865 t).2.1), (fun t => (frame_4e616865 t).2.2.1), (fun t => (frame_4e616865 t).2.2.2),
    read_reg_write, hw, hx, ite_false, BitVec.add_assoc, true_and, and_true]
  all_goals try rfl
  all_goals try (simp [execWords, BitVec.add_zero]; done)
  all_goals bv_omega

/-- The decoded body performs only two input loads before the XYZ store. -/
theorem vector32_body_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    let t := execWords vector32Body s
    t.mem = s.mem ∧ t.regs = (s.regs.write 10 (s.regs.read 10+16#64)).write 11 (s.regs.read 11+16#64) ∧
    t.pc = s.pc + 24#64 ∧ t.status = s.status := by
  have hw' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 10) 16 = true) := load_frame_3cc10543 t h
  have hx' (t : Arm64.State) (h : t.mem.canRead (t.regs.read 11) 16 = true) := load_frame_3cc10564 t h
  simp (config := {decide := true}) only [vector32Body, exec_cons,
    (fun t h => (hw' t h).1), (fun t h => (hw' t h).2.1), (fun t h => (hw' t h).2.2.1), (fun t h => (hw' t h).2.2.2),
    (fun t h => (hx' t h).1), (fun t h => (hx' t h).2.1), (fun t h => (hx' t h).2.2.1), (fun t h => (hx' t h).2.2.2),
    (fun t => (frame_6e23fc43 t).1), (fun t => (frame_6e23fc43 t).2.1), (fun t => (frame_6e23fc43 t).2.2.1), (fun t => (frame_6e23fc43 t).2.2.2),
    (fun t => (frame_4f819067 t).1), (fun t => (frame_4f819067 t).2.1), (fun t => (frame_4f819067 t).2.2.1), (fun t => (frame_4f819067 t).2.2.2),
    (fun t => (frame_4f809066 t).1), (fun t => (frame_4f809066 t).2.1), (fun t => (frame_4f809066 t).2.2.1), (fun t => (frame_4f809066 t).2.2.2),
    (fun t => (frame_6e23dc85 t).1), (fun t => (frame_6e23dc85 t).2.1), (fun t => (frame_6e23dc85 t).2.2.1), (fun t => (frame_6e23dc85 t).2.2.2),
    read_reg_write, hw, hx, ite_false, BitVec.add_assoc, true_and, and_true]
  rfl

theorem exec_append (a b : List (BitVec 32)) (s : Arm64.State) :
    execWords (a ++ b) s = execWords b (execWords a s) := by
  simp [execWords, List.foldl_append]

/-- The vector body's live constant and scalar numerator registers are preserved. -/
theorem vector64_body_live_with_fallback (s : Arm64.State) (j : BitVec 5) (hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 13 ∨ j = 14)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    (execWords vector64Body s).readVReg128 j = s.readVReg128 j := by
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [vector64Body, exec_cons, read_e617864, read_4e617863, read_6e64fc44, read_6e63fc43, read_4fc19085, read_e6168a7, read_e617a11, read_4fc19072, read_4fc09093, read_4e616a47, read_e616a66, read_4e617a10, read_6e71dc84, read_4fc09071, read_4e616a26, read_e616885, read_6e70dc63, read_4e616865,
      load_read_3cc10543, load_read_3cc10570, (fun t => (frame_e617864 t).1), (fun t => (frame_e617864 t).2.1), (fun t => (frame_4e617863 t).1), (fun t => (frame_4e617863 t).2.1), (fun t => (frame_6e64fc44 t).1), (fun t => (frame_6e64fc44 t).2.1), (fun t => (frame_6e63fc43 t).1), (fun t => (frame_6e63fc43 t).2.1), (fun t => (frame_4fc19085 t).1), (fun t => (frame_4fc19085 t).2.1), (fun t => (frame_e6168a7 t).1), (fun t => (frame_e6168a7 t).2.1),
      (fun t h => (load_frame_3cc10543 t h).1), (fun t h => (load_frame_3cc10543 t h).2.1),
      read_reg_write, hw, hx, ite_false, ite_true]

theorem vector64_body_live (s : Arm64.State) (j : BitVec 5) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    (execWords vector64Body s).readVReg128 j = s.readVReg128 j :=
  vector64_body_live_with_fallback s j (by rcases hj with h|h|h <;> simp [h]) hw hx

/-- The vector body's live constant and scalar numerator registers are preserved. -/
theorem vector32_body_live (s : Arm64.State) (j : BitVec 5) (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true) :
    (execWords vector32Body s).readVReg128 j = s.readVReg128 j := by
  rcases hj with rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [vector32Body, exec_cons, read_6e23fc43, read_4f819067, read_4f809066, read_6e23dc85,
      load_read_3cc10543, load_read_3cc10564, (fun t => (frame_6e23fc43 t).1), (fun t => (frame_6e23fc43 t).2.1),
      (fun t h => (load_frame_3cc10543 t h).1), (fun t h => (load_frame_3cc10543 t h).2.1),
      read_reg_write, hw, hx, ite_false, ite_true]

end StereoApprox.Row
