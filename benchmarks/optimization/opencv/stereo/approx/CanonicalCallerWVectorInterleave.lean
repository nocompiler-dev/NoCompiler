import CanonicalCallerWVectorArithmetic

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-! Register projections for the measured denominator arithmetic. The helper
functions evaluate the single decoded word on its explicit SIMD operands.
The projection lemmas establish independence from every other state field. -/
private def v_0f10a444 (v2 : BitVec 128) : BitVec 128 :=
  (execWords [0x0f10a444] ((default : Arm64.State).writeVReg128 2 v2)).readVReg128 4

private theorem read_0f10a444 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0f10a444] s).readVReg128 r =
      if r=4 then v_0f10a444 (s.readVReg128 2) else s.readVReg128 r := by
  by_cases h : r=4
  · subst r; rfl
  · change (if r=4 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_0f10a465 (v3 : BitVec 128) : BitVec 128 :=
  (execWords [0x0f10a465] ((default : Arm64.State).writeVReg128 3 v3)).readVReg128 5

private theorem read_0f10a465 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0f10a465] s).readVReg128 r =
      if r=5 then v_0f10a465 (s.readVReg128 3) else s.readVReg128 r := by
  by_cases h : r=5
  · subst r; rfl
  · change (if r=5 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_2f20a486 (v4 : BitVec 128) : BitVec 128 :=
  (execWords [0x2f20a486] ((default : Arm64.State).writeVReg128 4 v4)).readVReg128 6

private theorem read_2f20a486 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x2f20a486] s).readVReg128 r =
      if r=6 then v_2f20a486 (s.readVReg128 4) else s.readVReg128 r := by
  by_cases h : r=6
  · subst r; rfl
  · change (if r=6 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e61d8c6 (v6 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e61d8c6] ((default : Arm64.State).writeVReg128 6 v6)).readVReg128 6

private theorem read_6e61d8c6 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e61d8c6] s).readVReg128 r =
      if r=6 then v_6e61d8c6 (s.readVReg128 6) else s.readVReg128 r := by
  by_cases h : r=6
  · subst r; rfl
  · change (if r=6 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6f20a487 (v4 : BitVec 128) : BitVec 128 :=
  (execWords [0x6f20a487] ((default : Arm64.State).writeVReg128 4 v4)).readVReg128 7

private theorem read_6f20a487 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6f20a487] s).readVReg128 r =
      if r=7 then v_6f20a487 (s.readVReg128 4) else s.readVReg128 r := by
  by_cases h : r=7
  · subst r; rfl
  · change (if r=7 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e61d8e7 (v7 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e61d8e7] ((default : Arm64.State).writeVReg128 7 v7)).readVReg128 7

private theorem read_6e61d8e7 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e61d8e7] s).readVReg128 r =
      if r=7 then v_6e61d8e7 (s.readVReg128 7) else s.readVReg128 r := by
  by_cases h : r=7
  · subst r; rfl
  · change (if r=7 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_2f20a4b0 (v5 : BitVec 128) : BitVec 128 :=
  (execWords [0x2f20a4b0] ((default : Arm64.State).writeVReg128 5 v5)).readVReg128 16

private theorem read_2f20a4b0 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x2f20a4b0] s).readVReg128 r =
      if r=16 then v_2f20a4b0 (s.readVReg128 5) else s.readVReg128 r := by
  by_cases h : r=16
  · subst r; rfl
  · change (if r=16 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e61da10 (v16 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e61da10] ((default : Arm64.State).writeVReg128 16 v16)).readVReg128 16

private theorem read_6e61da10 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e61da10] s).readVReg128 r =
      if r=16 then v_6e61da10 (s.readVReg128 16) else s.readVReg128 r := by
  by_cases h : r=16
  · subst r; rfl
  · change (if r=16 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6f20a4b1 (v5 : BitVec 128) : BitVec 128 :=
  (execWords [0x6f20a4b1] ((default : Arm64.State).writeVReg128 5 v5)).readVReg128 17

private theorem read_6f20a4b1 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6f20a4b1] s).readVReg128 r =
      if r=17 then v_6f20a4b1 (s.readVReg128 5) else s.readVReg128 r := by
  by_cases h : r=17
  · subst r; rfl
  · change (if r=17 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e61da31 (v17 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e61da31] ((default : Arm64.State).writeVReg128 17 v17)).readVReg128 17

private theorem read_6e61da31 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e61da31] s).readVReg128 r =
      if r=17 then v_6e61da31 (s.readVReg128 17) else s.readVReg128 r := by
  by_cases h : r=17
  · subst r; rfl
  · change (if r=17 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e21d884 (v4 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e21d884] ((default : Arm64.State).writeVReg128 4 v4)).readVReg128 4

private theorem read_6e21d884 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e21d884] s).readVReg128 r =
      if r=4 then v_6e21d884 (s.readVReg128 4) else s.readVReg128 r := by
  by_cases h : r=4
  · subst r; rfl
  · change (if r=4 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e21d8a5 (v5 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e21d8a5] ((default : Arm64.State).writeVReg128 5 v5)).readVReg128 5

private theorem read_6e21d8a5 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e21d8a5] s).readVReg128 r =
      if r=5 then v_6e21d8a5 (s.readVReg128 5) else s.readVReg128 r := by
  by_cases h : r=5
  · subst r; rfl
  · change (if r=5 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e67e427 (v1 v7 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e67e427] (((default : Arm64.State).writeVReg128 1 v1).writeVReg128 7 v7)).readVReg128 7

private theorem read_4e67e427 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e67e427] s).readVReg128 r =
      if r=7 then v_4e67e427 (s.readVReg128 1) (s.readVReg128 7) else s.readVReg128 r := by
  by_cases h : r=7
  · subst r; rfl
  · change (if r=7 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e66e426 (v1 v6 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e66e426] (((default : Arm64.State).writeVReg128 1 v1).writeVReg128 6 v6)).readVReg128 6

private theorem read_4e66e426 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e66e426] s).readVReg128 r =
      if r=6 then v_4e66e426 (s.readVReg128 1) (s.readVReg128 6) else s.readVReg128 r := by
  by_cases h : r=6
  · subst r; rfl
  · change (if r=6 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e71e431 (v1 v17 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e71e431] (((default : Arm64.State).writeVReg128 1 v1).writeVReg128 17 v17)).readVReg128 17

private theorem read_4e71e431 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e71e431] s).readVReg128 r =
      if r=17 then v_4e71e431 (s.readVReg128 1) (s.readVReg128 17) else s.readVReg128 r := by
  by_cases h : r=17
  · subst r; rfl
  · change (if r=17 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e70e430 (v1 v16 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e70e430] (((default : Arm64.State).writeVReg128 1 v1).writeVReg128 16 v16)).readVReg128 16

private theorem read_4e70e430 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e70e430] s).readVReg128 r =
      if r=16 then v_4e70e430 (s.readVReg128 1) (s.readVReg128 16) else s.readVReg128 r := by
  by_cases h : r=16
  · subst r; rfl
  · change (if r=16 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_0e6b8442 (v2 v11 : BitVec 128) : BitVec 128 :=
  (execWords [0x0e6b8442] (((default : Arm64.State).writeVReg128 2 v2).writeVReg128 11 v11)).readVReg128 2

private theorem read_0e6b8442 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0e6b8442] s).readVReg128 r =
      if r=2 then v_0e6b8442 (s.readVReg128 2) (s.readVReg128 11) else s.readVReg128 r := by
  by_cases h : r=2
  · subst r; rfl
  · change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_0e6b8463 (v3 v11 : BitVec 128) : BitVec 128 :=
  (execWords [0x0e6b8463] (((default : Arm64.State).writeVReg128 3 v3).writeVReg128 11 v11)).readVReg128 3

private theorem read_0e6b8463 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0e6b8463] s).readVReg128 r =
      if r=3 then v_0e6b8463 (s.readVReg128 3) (s.readVReg128 11) else s.readVReg128 r := by
  by_cases h : r=3
  · subst r; rfl
  · change (if r=3 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_2e623582 (v12 v2 : BitVec 128) : BitVec 128 :=
  (execWords [0x2e623582] (((default : Arm64.State).writeVReg128 12 v12).writeVReg128 2 v2)).readVReg128 2

private theorem read_2e623582 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x2e623582] s).readVReg128 r =
      if r=2 then v_2e623582 (s.readVReg128 12) (s.readVReg128 2) else s.readVReg128 r := by
  by_cases h : r=2
  · subst r; rfl
  · change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_2e633583 (v12 v3 : BitVec 128) : BitVec 128 :=
  (execWords [0x2e633583] (((default : Arm64.State).writeVReg128 12 v12).writeVReg128 3 v3)).readVReg128 3

private theorem read_2e633583 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x2e633583] s).readVReg128 r =
      if r=3 then v_2e633583 (s.readVReg128 12) (s.readVReg128 3) else s.readVReg128 r := by
  by_cases h : r=3
  · subst r; rfl
  · change (if r=3 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e8718c6 (v6 v7 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e8718c6] (((default : Arm64.State).writeVReg128 6 v6).writeVReg128 7 v7)).readVReg128 6

private theorem read_4e8718c6 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e8718c6] s).readVReg128 r =
      if r=6 then v_4e8718c6 (s.readVReg128 6) (s.readVReg128 7) else s.readVReg128 r := by
  by_cases h : r=6
  · subst r; rfl
  · change (if r=6 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e911a07 (v16 v17 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e911a07] (((default : Arm64.State).writeVReg128 16 v16).writeVReg128 17 v17)).readVReg128 7

private theorem read_4e911a07 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e911a07] s).readVReg128 r =
      if r=7 then v_4e911a07 (s.readVReg128 16) (s.readVReg128 17) else s.readVReg128 r := by
  by_cases h : r=7
  · subst r; rfl
  · change (if r=7 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_0f10a442 (v2 : BitVec 128) : BitVec 128 :=
  (execWords [0x0f10a442] ((default : Arm64.State).writeVReg128 2 v2)).readVReg128 2

private theorem read_0f10a442 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0f10a442] s).readVReg128 r =
      if r=2 then v_0f10a442 (s.readVReg128 2) else s.readVReg128 r := by
  by_cases h : r=2
  · subst r; rfl
  · change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e32dc84 (v4 v18 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e32dc84] (((default : Arm64.State).writeVReg128 4 v4).writeVReg128 18 v18)).readVReg128 4

private theorem read_6e32dc84 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e32dc84] s).readVReg128 r =
      if r=4 then v_6e32dc84 (s.readVReg128 4) (s.readVReg128 18) else s.readVReg128 r := by
  by_cases h : r=4
  · subst r; rfl
  · change (if r=4 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_0f10a463 (v3 : BitVec 128) : BitVec 128 :=
  (execWords [0x0f10a463] ((default : Arm64.State).writeVReg128 3 v3)).readVReg128 3

private theorem read_0f10a463 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0f10a463] s).readVReg128 r =
      if r=3 then v_0f10a463 (s.readVReg128 3) else s.readVReg128 r := by
  by_cases h : r=3
  · subst r; rfl
  · change (if r=3 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e32dca5 (v5 v18 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e32dca5] (((default : Arm64.State).writeVReg128 5 v5).writeVReg128 18 v18)).readVReg128 5

private theorem read_6e32dca5 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e32dca5] s).readVReg128 r =
      if r=5 then v_6e32dca5 (s.readVReg128 5) (s.readVReg128 18) else s.readVReg128 r := by
  by_cases h : r=5
  · subst r; rfl
  · change (if r=5 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e661c42 (v2 v6 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e661c42] (((default : Arm64.State).writeVReg128 2 v2).writeVReg128 6 v6)).readVReg128 2

private theorem read_4e661c42 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e661c42] s).readVReg128 r =
      if r=2 then v_4e661c42 (s.readVReg128 2) (s.readVReg128 6) else s.readVReg128 r := by
  by_cases h : r=2
  · subst r; rfl
  · change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e731c82 (v2 v4 v19 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e731c82] ((((default : Arm64.State).writeVReg128 2 v2).writeVReg128 4 v4).writeVReg128 19 v19)).readVReg128 2

private theorem read_6e731c82 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e731c82] s).readVReg128 r =
      if r=2 then v_6e731c82 (s.readVReg128 2) (s.readVReg128 4) (s.readVReg128 19) else s.readVReg128 r := by
  by_cases h : r=2
  · subst r; rfl
  · change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_4e671c63 (v3 v7 : BitVec 128) : BitVec 128 :=
  (execWords [0x4e671c63] (((default : Arm64.State).writeVReg128 3 v3).writeVReg128 7 v7)).readVReg128 3

private theorem read_4e671c63 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4e671c63] s).readVReg128 r =
      if r=3 then v_4e671c63 (s.readVReg128 3) (s.readVReg128 7) else s.readVReg128 r := by
  by_cases h : r=3
  · subst r; rfl
  · change (if r=3 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

private def v_6e731ca3 (v3 v5 v19 : BitVec 128) : BitVec 128 :=
  (execWords [0x6e731ca3] ((((default : Arm64.State).writeVReg128 3 v3).writeVReg128 5 v5).writeVReg128 19 v19)).readVReg128 3

private theorem read_6e731ca3 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e731ca3] s).readVReg128 r =
      if r=3 then v_6e731ca3 (s.readVReg128 3) (s.readVReg128 5) (s.readVReg128 19) else s.readVReg128 r := by
  by_cases h : r=3
  · subst r; rfl
  · change (if r=3 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h,ite_eq_right h]

def wVectorLowWords : List (BitVec 32) := [0x0f10a444, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x4e67e427, 0x4e66e426, 0x4e8718c6, 0x6e21d884, 0x6e32dc84, 0x0e6b8442, 0x2e623582, 0x0f10a442, 0x4e661c42, 0x6e731c82]

theorem w_interleave_low (s : Arm64.State) :
    (execWords ((callerVectorGuardWords.drop 1).take 30) s).readVReg128 2 =
      (execWords wVectorLowWords s).readVReg128 2 := by
  rw [show (callerVectorGuardWords.drop 1).take 30 =
    [0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3] by decide]
  unfold wVectorLowWords
  simp only [exec_cons,read_0f10a444,read_0f10a465,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_6e21d884,read_6e21d8a5,read_4e67e427,read_4e66e426,read_4e71e431,read_4e70e430,read_0e6b8442,read_0e6b8463,read_2e623582,read_2e633583,read_4e8718c6,read_4e911a07,read_0f10a442,read_6e32dc84,read_0f10a463,read_6e32dca5,read_4e661c42,read_6e731c82,read_4e671c63,read_6e731ca3,BitVec.reduceEq,ite_true,ite_false]

def wVectorHighWords : List (BitVec 32) := [0x0f10a465, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x4e71e431, 0x4e70e430, 0x4e911a07, 0x6e21d8a5, 0x6e32dca5, 0x0e6b8463, 0x2e633583, 0x0f10a463, 0x4e671c63, 0x6e731ca3]

theorem w_interleave_high (s : Arm64.State) :
    (execWords ((callerVectorGuardWords.drop 1).take 30) s).readVReg128 3 =
      (execWords wVectorHighWords s).readVReg128 3 := by
  rw [show (callerVectorGuardWords.drop 1).take 30 =
    [0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3] by decide]
  unfold wVectorHighWords
  simp only [exec_cons,read_0f10a444,read_0f10a465,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_6e21d884,read_6e21d8a5,read_4e67e427,read_4e66e426,read_4e71e431,read_4e70e430,read_0e6b8442,read_0e6b8463,read_2e623582,read_2e633583,read_4e8718c6,read_4e911a07,read_0f10a442,read_6e32dc84,read_0f10a463,read_6e32dca5,read_4e661c42,read_6e731c82,read_4e671c63,read_6e731ca3,BitVec.reduceEq,ite_true,ite_false]

#print axioms w_interleave_low
#print axioms w_interleave_high

end StereoApprox.Canonical
