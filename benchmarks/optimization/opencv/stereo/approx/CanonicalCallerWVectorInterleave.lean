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

private theorem w_low_cut (s a b c d t : Arm64.State)
    (ha : a=execWords [0x0f10a444] s)
    (hb : b=execWords [0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x4e67e427, 0x4e66e426, 0x4e8718c6] a)
    (hc : c=execWords [0x6e21d884, 0x6e32dc84] b)
    (hd : d=execWords [0x0e6b8442, 0x2e623582, 0x0f10a442] c)
    (ht : t=execWords [0x4e661c42, 0x6e731c82] d)
    (ds : Nat → Fin 65536) (m : Fin 65536)
    (input : ∀ j<4, lane16 (s.readVReg128 2) j=BitVec.ofNat 16 (ds j).val)
    (minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val))
    (offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16)
    (range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16)
    (scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32)
    (placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32)
    (i : Nat) (hi : i<4) :
    lane32 (t.readVReg128 2) i=fastPreW (BitVec.ofNat 16 (ds i).val) (BitVec.ofNat 16 m.val) := by
  have F1_1 : a.readVReg128 1=s.readVReg128 1 := by
    rw [ha]; simp only [exec_cons,read_0f10a444,BitVec.reduceEq,ite_true,ite_false]
  have F1_2 : a.readVReg128 2=s.readVReg128 2 := by
    rw [ha]; simp only [exec_cons,read_0f10a444,BitVec.reduceEq,ite_true,ite_false]
  have F1_11 : a.readVReg128 11=s.readVReg128 11 := by
    rw [ha]; simp only [exec_cons,read_0f10a444,BitVec.reduceEq,ite_true,ite_false]
  have F1_12 : a.readVReg128 12=s.readVReg128 12 := by
    rw [ha]; simp only [exec_cons,read_0f10a444,BitVec.reduceEq,ite_true,ite_false]
  have F1_18 : a.readVReg128 18=s.readVReg128 18 := by
    rw [ha]; simp only [exec_cons,read_0f10a444,BitVec.reduceEq,ite_true,ite_false]
  have F1_19 : a.readVReg128 19=s.readVReg128 19 := by
    rw [ha]; simp only [exec_cons,read_0f10a444,BitVec.reduceEq,ite_true,ite_false]
  have F2_4 : b.readVReg128 4=a.readVReg128 4 := by
    rw [hb]; simp only [exec_cons,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_4e67e427,read_4e66e426,read_4e8718c6,BitVec.reduceEq,ite_true,ite_false]
  have F2_2 : b.readVReg128 2=a.readVReg128 2 := by
    rw [hb]; simp only [exec_cons,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_4e67e427,read_4e66e426,read_4e8718c6,BitVec.reduceEq,ite_true,ite_false]
  have F2_11 : b.readVReg128 11=a.readVReg128 11 := by
    rw [hb]; simp only [exec_cons,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_4e67e427,read_4e66e426,read_4e8718c6,BitVec.reduceEq,ite_true,ite_false]
  have F2_12 : b.readVReg128 12=a.readVReg128 12 := by
    rw [hb]; simp only [exec_cons,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_4e67e427,read_4e66e426,read_4e8718c6,BitVec.reduceEq,ite_true,ite_false]
  have F2_18 : b.readVReg128 18=a.readVReg128 18 := by
    rw [hb]; simp only [exec_cons,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_4e67e427,read_4e66e426,read_4e8718c6,BitVec.reduceEq,ite_true,ite_false]
  have F2_19 : b.readVReg128 19=a.readVReg128 19 := by
    rw [hb]; simp only [exec_cons,read_2f20a486,read_6e61d8c6,read_6f20a487,read_6e61d8e7,read_4e67e427,read_4e66e426,read_4e8718c6,BitVec.reduceEq,ite_true,ite_false]
  have F3_2 : c.readVReg128 2=b.readVReg128 2 := by
    rw [hc]; simp only [exec_cons,read_6e21d884,read_6e32dc84,BitVec.reduceEq,ite_true,ite_false]
  have F3_6 : c.readVReg128 6=b.readVReg128 6 := by
    rw [hc]; simp only [exec_cons,read_6e21d884,read_6e32dc84,BitVec.reduceEq,ite_true,ite_false]
  have F3_11 : c.readVReg128 11=b.readVReg128 11 := by
    rw [hc]; simp only [exec_cons,read_6e21d884,read_6e32dc84,BitVec.reduceEq,ite_true,ite_false]
  have F3_12 : c.readVReg128 12=b.readVReg128 12 := by
    rw [hc]; simp only [exec_cons,read_6e21d884,read_6e32dc84,BitVec.reduceEq,ite_true,ite_false]
  have F3_19 : c.readVReg128 19=b.readVReg128 19 := by
    rw [hc]; simp only [exec_cons,read_6e21d884,read_6e32dc84,BitVec.reduceEq,ite_true,ite_false]
  have F4_4 : d.readVReg128 4=c.readVReg128 4 := by
    rw [hd]; simp only [exec_cons,read_0e6b8442,read_2e623582,read_0f10a442,BitVec.reduceEq,ite_true,ite_false]
  have F4_6 : d.readVReg128 6=c.readVReg128 6 := by
    rw [hd]; simp only [exec_cons,read_0e6b8442,read_2e623582,read_0f10a442,BitVec.reduceEq,ite_true,ite_false]
  have F4_19 : d.readVReg128 19=c.readVReg128 19 := by
    rw [hd]; simp only [exec_cons,read_0e6b8442,read_2e623582,read_0f10a442,BitVec.reduceEq,ite_true,ite_false]
  have Wide : ∀ j<4, lane32 (a.readVReg128 4) j=(BitVec.ofNat 16 (ds j).val).signExtend 32 := by
    intro j hj
    rw [ha,sshll16_lane s j hj,input j hj]
  have Min : 16≤(BitVec.ofNat 16 (ds i).val).toInt → (BitVec.ofNat 16 (ds i).val).toInt≤4096 →
      lane32 (d.readVReg128 6) i=if ds i=m then ~~~0#32 else 0#32 := by
    intro hl hu
    rw [F4_6,F3_6,hb]
    exact vector_min_pack a i hi ds m (fun j hj => by rw [F1_1]; exact minimum j hj) Wide hl hu
  have Product : 16≤(BitVec.ofNat 16 (ds i).val).toInt → (BitVec.ofNat 16 (ds i).val).toInt≤4096 →
      lane32 (d.readVReg128 4) i=specializedDenominator32 (BitVec.ofNat 16 (ds i).val) := by
    intro hl hu
    rw [F4_4,hc,vector_w_product b i hi,F2_4,Wide i hi,F2_18,F1_18,scale i hi]
    exact (caller_unsigned_conversions (ds i) hl hu).2
  have Range : lane32 (d.readVReg128 2) i=
      if BitVec.ofNat 16 (ds i).val-16#16<4081#16 then ~~~0#32 else 0#32 := by
    rw [hd,vector_range_widen c i hi
      (by rw [F3_11,F2_11,F1_11]; exact offset i hi)
      (by rw [F3_12,F2_12,F1_12]; exact range i hi),
      F3_2,F2_2,F1_2,input i hi]
  rw [ht]
  exact vector_w_final_select d i hi (ds i) m Range Min Product
    (by rw [F4_19,F3_19,F2_19,F1_19]; exact placeholder i hi)

theorem w_vector_low_exact (s : Arm64.State)
    (ds : Nat → Fin 65536) (m : Fin 65536)
    (input : ∀ j<4, lane16 (s.readVReg128 2) j=BitVec.ofNat 16 (ds j).val)
    (minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val))
    (offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16)
    (range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16)
    (scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32)
    (placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32)
    (i : Nat) (hi : i<4) :
    lane32 ((execWords ((callerVectorGuardWords.drop 1).take 30) s).readVReg128 2) i=
      fastPreW (BitVec.ofNat 16 (ds i).val) (BitVec.ofNat 16 m.val) := by
  let a := execWords [0x0f10a444] s
  let b := execWords [0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x4e67e427, 0x4e66e426, 0x4e8718c6] a
  let c := execWords [0x6e21d884, 0x6e32dc84] b
  let d := execWords [0x0e6b8442, 0x2e623582, 0x0f10a442] c
  let t := execWords [0x4e661c42, 0x6e731c82] d
  have R := w_low_cut s a b c d t rfl rfl rfl rfl rfl ds m input minimum offset range scale placeholder i hi
  rw [w_interleave_low]
  have E : execWords wVectorLowWords s=t := by
    unfold t d c b a
    rw [show wVectorLowWords=[0x0f10a444]++[0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x4e67e427, 0x4e66e426, 0x4e8718c6]++[0x6e21d884, 0x6e32dc84]++[0x0e6b8442, 0x2e623582, 0x0f10a442]++[0x4e661c42, 0x6e731c82] by decide]
    simp only [execWords,List.foldl_append]
  rw [E]
  exact R

#print axioms w_vector_low_exact

private theorem w_high_cut (s a b c d t : Arm64.State)
    (ha : a=execWords [0x0f10a465] s)
    (hb : b=execWords [0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x4e71e431, 0x4e70e430, 0x4e911a07] a)
    (hc : c=execWords [0x6e21d8a5, 0x6e32dca5] b)
    (hd : d=execWords [0x0e6b8463, 0x2e633583, 0x0f10a463] c)
    (ht : t=execWords [0x4e671c63, 0x6e731ca3] d)
    (ds : Nat → Fin 65536) (m : Fin 65536)
    (input : ∀ j<4, lane16 (s.readVReg128 3) j=BitVec.ofNat 16 (ds j).val)
    (minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val))
    (offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16)
    (range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16)
    (scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32)
    (placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32)
    (i : Nat) (hi : i<4) :
    lane32 (t.readVReg128 3) i=fastPreW (BitVec.ofNat 16 (ds i).val) (BitVec.ofNat 16 m.val) := by
  have F1_1 : a.readVReg128 1=s.readVReg128 1 := by
    rw [ha]; simp only [exec_cons,read_0f10a465,BitVec.reduceEq,ite_true,ite_false]
  have F1_3 : a.readVReg128 3=s.readVReg128 3 := by
    rw [ha]; simp only [exec_cons,read_0f10a465,BitVec.reduceEq,ite_true,ite_false]
  have F1_11 : a.readVReg128 11=s.readVReg128 11 := by
    rw [ha]; simp only [exec_cons,read_0f10a465,BitVec.reduceEq,ite_true,ite_false]
  have F1_12 : a.readVReg128 12=s.readVReg128 12 := by
    rw [ha]; simp only [exec_cons,read_0f10a465,BitVec.reduceEq,ite_true,ite_false]
  have F1_18 : a.readVReg128 18=s.readVReg128 18 := by
    rw [ha]; simp only [exec_cons,read_0f10a465,BitVec.reduceEq,ite_true,ite_false]
  have F1_19 : a.readVReg128 19=s.readVReg128 19 := by
    rw [ha]; simp only [exec_cons,read_0f10a465,BitVec.reduceEq,ite_true,ite_false]
  have F2_5 : b.readVReg128 5=a.readVReg128 5 := by
    rw [hb]; simp only [exec_cons,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_4e71e431,read_4e70e430,read_4e911a07,BitVec.reduceEq,ite_true,ite_false]
  have F2_3 : b.readVReg128 3=a.readVReg128 3 := by
    rw [hb]; simp only [exec_cons,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_4e71e431,read_4e70e430,read_4e911a07,BitVec.reduceEq,ite_true,ite_false]
  have F2_11 : b.readVReg128 11=a.readVReg128 11 := by
    rw [hb]; simp only [exec_cons,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_4e71e431,read_4e70e430,read_4e911a07,BitVec.reduceEq,ite_true,ite_false]
  have F2_12 : b.readVReg128 12=a.readVReg128 12 := by
    rw [hb]; simp only [exec_cons,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_4e71e431,read_4e70e430,read_4e911a07,BitVec.reduceEq,ite_true,ite_false]
  have F2_18 : b.readVReg128 18=a.readVReg128 18 := by
    rw [hb]; simp only [exec_cons,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_4e71e431,read_4e70e430,read_4e911a07,BitVec.reduceEq,ite_true,ite_false]
  have F2_19 : b.readVReg128 19=a.readVReg128 19 := by
    rw [hb]; simp only [exec_cons,read_2f20a4b0,read_6e61da10,read_6f20a4b1,read_6e61da31,read_4e71e431,read_4e70e430,read_4e911a07,BitVec.reduceEq,ite_true,ite_false]
  have F3_3 : c.readVReg128 3=b.readVReg128 3 := by
    rw [hc]; simp only [exec_cons,read_6e21d8a5,read_6e32dca5,BitVec.reduceEq,ite_true,ite_false]
  have F3_7 : c.readVReg128 7=b.readVReg128 7 := by
    rw [hc]; simp only [exec_cons,read_6e21d8a5,read_6e32dca5,BitVec.reduceEq,ite_true,ite_false]
  have F3_11 : c.readVReg128 11=b.readVReg128 11 := by
    rw [hc]; simp only [exec_cons,read_6e21d8a5,read_6e32dca5,BitVec.reduceEq,ite_true,ite_false]
  have F3_12 : c.readVReg128 12=b.readVReg128 12 := by
    rw [hc]; simp only [exec_cons,read_6e21d8a5,read_6e32dca5,BitVec.reduceEq,ite_true,ite_false]
  have F3_19 : c.readVReg128 19=b.readVReg128 19 := by
    rw [hc]; simp only [exec_cons,read_6e21d8a5,read_6e32dca5,BitVec.reduceEq,ite_true,ite_false]
  have F4_5 : d.readVReg128 5=c.readVReg128 5 := by
    rw [hd]; simp only [exec_cons,read_0e6b8463,read_2e633583,read_0f10a463,BitVec.reduceEq,ite_true,ite_false]
  have F4_7 : d.readVReg128 7=c.readVReg128 7 := by
    rw [hd]; simp only [exec_cons,read_0e6b8463,read_2e633583,read_0f10a463,BitVec.reduceEq,ite_true,ite_false]
  have F4_19 : d.readVReg128 19=c.readVReg128 19 := by
    rw [hd]; simp only [exec_cons,read_0e6b8463,read_2e633583,read_0f10a463,BitVec.reduceEq,ite_true,ite_false]
  have Wide : ∀ j<4, lane32 (a.readVReg128 5) j=(BitVec.ofNat 16 (ds j).val).signExtend 32 := by
    intro j hj
    rw [ha,sshll16_other s j hj,input j hj]
  have Min : 16≤(BitVec.ofNat 16 (ds i).val).toInt → (BitVec.ofNat 16 (ds i).val).toInt≤4096 →
      lane32 (d.readVReg128 7) i=if ds i=m then ~~~0#32 else 0#32 := by
    intro hl hu
    rw [F4_7,F3_7,hb]
    exact vector_min_pack_high a i hi ds m (fun j hj => by rw [F1_1]; exact minimum j hj) Wide hl hu
  have Product : 16≤(BitVec.ofNat 16 (ds i).val).toInt → (BitVec.ofNat 16 (ds i).val).toInt≤4096 →
      lane32 (d.readVReg128 5) i=specializedDenominator32 (BitVec.ofNat 16 (ds i).val) := by
    intro hl hu
    rw [F4_5,hc,vector_w_product_high b i hi,F2_5,Wide i hi,F2_18,F1_18,scale i hi]
    exact (caller_unsigned_conversions (ds i) hl hu).2
  have Range : lane32 (d.readVReg128 3) i=
      if BitVec.ofNat 16 (ds i).val-16#16<4081#16 then ~~~0#32 else 0#32 := by
    rw [hd,vector_range_widen_high c i hi
      (by rw [F3_11,F2_11,F1_11]; exact offset i hi)
      (by rw [F3_12,F2_12,F1_12]; exact range i hi),
      F3_3,F2_3,F1_3,input i hi]
  rw [ht]
  exact vector_w_final_select_high d i hi (ds i) m Range Min Product
    (by rw [F4_19,F3_19,F2_19,F1_19]; exact placeholder i hi)

theorem w_vector_high_exact (s : Arm64.State)
    (ds : Nat → Fin 65536) (m : Fin 65536)
    (input : ∀ j<4, lane16 (s.readVReg128 3) j=BitVec.ofNat 16 (ds j).val)
    (minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val))
    (offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16)
    (range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16)
    (scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32)
    (placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32)
    (i : Nat) (hi : i<4) :
    lane32 ((execWords ((callerVectorGuardWords.drop 1).take 30) s).readVReg128 3) i=
      fastPreW (BitVec.ofNat 16 (ds i).val) (BitVec.ofNat 16 m.val) := by
  let a := execWords [0x0f10a465] s
  let b := execWords [0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x4e71e431, 0x4e70e430, 0x4e911a07] a
  let c := execWords [0x6e21d8a5, 0x6e32dca5] b
  let d := execWords [0x0e6b8463, 0x2e633583, 0x0f10a463] c
  let t := execWords [0x4e671c63, 0x6e731ca3] d
  have R := w_high_cut s a b c d t rfl rfl rfl rfl rfl ds m input minimum offset range scale placeholder i hi
  rw [w_interleave_high]
  have E : execWords wVectorHighWords s=t := by
    unfold t d c b a
    rw [show wVectorHighWords=[0x0f10a465]++[0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x4e71e431, 0x4e70e430, 0x4e911a07]++[0x6e21d8a5, 0x6e32dca5]++[0x0e6b8463, 0x2e633583, 0x0f10a463]++[0x4e671c63, 0x6e731ca3] by decide]
    simp only [execWords,List.foldl_append]
  rw [E]
  exact R

#print axioms w_vector_high_exact

def wArithmeticWords := (callerVectorGuardWords.drop 1).take 30

private def WArithmeticFrame (s t : Arm64.State) : Prop :=
  t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧
  (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 → t.readVReg128 r=s.readVReg128 r)

private theorem w_arithmetic_single (w : BitVec 32) (s : Arm64.State) (h : w ∈ wArithmeticWords) :
    WArithmeticFrame s (execWords [w] s) := by
  rw [show wArithmeticWords=[0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3] by decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    subst w
    refine ⟨rfl,rfl,rfl,?_⟩
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem w_arithmetic_frame (s : Arm64.State) (ws : List (BitVec 32))
    (h : ∀ w ∈ ws, w ∈ wArithmeticWords) :
    WArithmeticFrame s (execWords ws s) := by
  induction ws generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | cons w ws ih =>
    let a := execWords [w] s
    have A := w_arithmetic_single w s (h w (by simp))
    have B := ih a (fun v hv => h v (by simp [hv]))
    have E : execWords (w::ws) s=execWords ws a := rfl
    rw [E]
    exact ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans A.2.2.1,
      fun r hr => (B.2.2.2 r hr).trans (A.2.2.2 r hr)⟩

theorem w_arithmetic_full_frame (s : Arm64.State) :
    let t := execWords wArithmeticWords s
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 → t.readVReg128 r=s.readVReg128 r) :=
  w_arithmetic_frame s wArithmeticWords (fun _ h => h)

#print axioms w_arithmetic_full_frame

private theorem w_arithmetic_single_pc (w : BitVec 32) (s : Arm64.State) (h : w ∈ wArithmeticWords) :
    (execWords [w] s).pc=s.pc+4#64 := by
  rw [show wArithmeticWords=[0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3] by decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w; rfl

theorem w_arithmetic_pc (s : Arm64.State) (ws : List (BitVec 32))
    (h : ∀ w ∈ ws, w ∈ wArithmeticWords) :
    (execWords ws s).pc=s.pc+BitVec.ofNat 64 (4*ws.length) := by
  induction ws generalizing s with
  | nil => change s.pc=s.pc+0#64; bv_omega
  | cons w ws ih =>
    let a := execWords [w] s
    have A := w_arithmetic_single_pc w s (h w (by simp))
    have B := ih a (fun v hv => h v (by simp [hv]))
    have E : execWords (w::ws) s=execWords ws a := rfl
    rw [E,B]
    change (execWords [w] s).pc+BitVec.ofNat 64 (4*ws.length)=_
    rw [A,List.length_cons,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega

#print axioms w_arithmetic_pc

private theorem w_arithmetic_single_sp (w : BitVec 32) (s : Arm64.State) (h : w ∈ wArithmeticWords) :
    (execWords [w] s).sp=s.sp := by
  rw [show wArithmeticWords=[0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3] by decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w; rfl

theorem w_arithmetic_sp (s : Arm64.State) (ws : List (BitVec 32))
    (h : ∀ w ∈ ws, w ∈ wArithmeticWords) :
    (execWords ws s).sp=s.sp := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    let a := execWords [w] s
    have A := w_arithmetic_single_sp w s (h w (by simp))
    have B := ih a (fun v hv => h v (by simp [hv]))
    have E : execWords (w::ws) s=execWords ws a := rfl
    rw [E,B]; exact A

#print axioms w_arithmetic_sp

end StereoApprox.Canonical
