import BMSadArithmetic
namespace StereoApprox
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

/-- Small opaque instruction effects avoid expanding vector arithmetic while
proving frame conditions. -/
theorem ushll_effect (s : Arm64.State) :
    executeWords [0x2f08a614] s = (s.writeVReg128 20 (ushllRes false 8 0 (s.readVReg128 16))).advancePC := by rfl

theorem uqadd_effect (s : Arm64.State) :
    executeWords [0x6e740e52] s =
      ((s.writeVReg128 18 (uqadd (s.readVReg128 18) (s.readVReg128 20))).orFpsr
        ((evalSimdThreeSameExtSatFlags true true 1#2 1#5 0 (s.readVReg128 18) (s.readVReg128 20)).getD 0)).advancePC := by rfl

theorem ushll2_effect (s : Arm64.State) :
    executeWords [0x6f08a610] s = (s.writeVReg128 16 (ushllRes true 8 0 (s.readVReg128 16))).advancePC := by rfl

theorem uqadd2_effect (s : Arm64.State) :
    executeWords [0x6e700e70] s =
      ((s.writeVReg128 16 (uqadd (s.readVReg128 19) (s.readVReg128 16))).orFpsr
        ((evalSimdThreeSameExtSatFlags true true 1#2 1#5 0 (s.readVReg128 19) (s.readVReg128 16)).getD 0)).advancePC := by rfl

theorem sshll_effect (s : Arm64.State) :
    executeWords [0x0f08a633] s = (s.writeVReg128 19
      ((evalSimdImmShiftNonZeroExt false false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0)).advancePC := by rfl

theorem sshll2_effect (s : Arm64.State) :
    executeWords [0x4f08a631] s = (s.writeVReg128 17
      ((evalSimdImmShiftNonZeroExt true false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0)).advancePC := by rfl

theorem sqsub_effect (s : Arm64.State) :
    executeWords [0x4e732e52] s =
      ((s.writeVReg128 18 (sqsub (s.readVReg128 18) (s.readVReg128 19))).orFpsr
        ((evalSimdThreeSameExtSatFlags true false 1#2 5#5 0 (s.readVReg128 18) (s.readVReg128 19)).getD 0)).advancePC := by rfl

theorem sqsub2_effect (s : Arm64.State) :
    executeWords [0x4e712e10] s =
      ((s.writeVReg128 16 (sqsub (s.readVReg128 16) (s.readVReg128 17))).orFpsr
        ((evalSimdThreeSameExtSatFlags true false 1#2 5#5 0 (s.readVReg128 16) (s.readVReg128 17)).getD 0)).advancePC := by rfl

theorem usubl_effect (s : Arm64.State) :
    executeWords [0x2e312214] s = (s.writeVReg128 20
      (evalSimdThreeDiff false true 0#2 2#4 0 (s.readVReg128 16) (s.readVReg128 17))).advancePC := by rfl

theorem usubl2_effect (s : Arm64.State) :
    executeWords [0x6e312210] s = (s.writeVReg128 16
      (evalSimdThreeDiff true true 0#2 2#4 0 (s.readVReg128 16) (s.readVReg128 17))).advancePC := by rfl

theorem add_effect (s : Arm64.State) :
    executeWords [0x4e748652] s = (s.writeVReg128 18 (zipSimdLanes true 16
      (s.readVReg128 18) (s.readVReg128 20) (fun a b => a + b))).advancePC := by rfl

theorem add2_effect (s : Arm64.State) :
    executeWords [0x4e708670] s = (s.writeVReg128 16 (zipSimdLanes true 16
      (s.readVReg128 19) (s.readVReg128 16) (fun a b => a + b))).advancePC := by rfl

theorem execute_cons (w v : BitVec 32) (ws : List (BitVec 32)) (s : Arm64.State) :
    executeWords (w :: v :: ws) s = executeWords (v :: ws) (executeWords [w] s) := by rfl

theorem execute_nil (s : Arm64.State) : executeWords [] s = s := by rfl

/-- Explicit normalization of all arithmetic state effects. -/
theorem original_effects (s : Arm64.State) :
    executeWords originalArithmetic s = { s with
      vregs := (executeWords originalArithmetic s).vregs
      fpsr := (executeWords originalArithmetic s).fpsr
      pc := (executeWords originalArithmetic s).pc } := by
  -- rewriting the single-step formulas avoids the large ASL term reductions
  simp only [originalArithmetic, execute_cons, ushll_effect, uqadd_effect, ushll2_effect,
    uqadd2_effect, sshll_effect, sshll2_effect, sqsub_effect, sqsub2_effect,
    State.writeVReg128, State.orFpsr, State.advancePC]

theorem optimized_effects (s : Arm64.State) :
    executeWords optimizedArithmetic s = { s with
      vregs := (executeWords optimizedArithmetic s).vregs
      pc := (executeWords optimizedArithmetic s).pc } := by
  simp only [optimizedArithmetic, execute_cons, usubl_effect, usubl2_effect, add_effect,
    add2_effect, State.writeVReg128, State.advancePC]

/-- Scratch registers that can differ immediately before the common STP.
The two store source registers must still agree at this point. -/
def clearDead (s : Arm64.State) : Arm64.State :=
  ((s.writeVReg128 17 0).writeVReg128 19 0).writeVReg128 20 0

theorem arithmetic_frame (s : Arm64.State) (h : ArithmeticRanges s) :
    clearDead ((executeWords originalArithmetic s).setPC 0) =
    clearDead ((executeWords optimizedArithmetic s).setPC 0) := by
  have hf := (arithmetic_flags s h).1
  have h18 := (arithmetic_outputs s h).1
  have h16 := (arithmetic_outputs s h).2
  conv => lhs; rw [original_effects s]
  conv => rhs; rw [optimized_effects s]
  simp only [clearDead, State.setPC, State.writeVReg128, hf, State.mk.injEq, true_and, and_true]
  apply Arm64.VRegFile.ext
  funext i
  simp only [VRegFile.write, State.readVReg128, VRegFile.read] at h18 h16 ⊢
  by_cases i20 : i = 20
  · simp only [i20, ite_true]
  by_cases i19 : i = 19
  · simp only [i19, ite_true]
  by_cases i17 : i = 17
  · simp only [i17, ite_true]
  by_cases i16 : i = 16
  · simp only [i16]; exact h16
  by_cases i18 : i = 18
  · simp only [i18]; exact h18
  simp only [originalArithmetic, optimizedArithmetic, execute_cons, ushll_effect, uqadd_effect,
    ushll2_effect, uqadd2_effect, sshll_effect, sshll2_effect, sqsub_effect, sqsub2_effect,
    usubl_effect, usubl2_effect, add_effect, add2_effect, State.writeVReg128, State.orFpsr,
    State.advancePC, VRegFile.write, i20, i19, i17, i16, i18, ite_false]

end StereoApprox
