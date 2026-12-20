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

end StereoApprox.Row
