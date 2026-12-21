import CanonicalCallerStore

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def signedDisparity64 (d : BitVec 16) : BitVec 64 :=
  evalIntToFp64_32 false (d.signExtend 32)

/-- The integer-to-double conversion represents every signed disparity exactly. -/
theorem signed_disparity_value : ∀ i : Fin 65536,
    fpVal fpFormat64 (signedDisparity64 (BitVec.ofNat 16 i.val)) =
      some ((BitVec.ofNat 16 i.val).toInt : Rat) := by
  native_decide

private theorem signed_disparity_zero : ∀ i : Fin 65536,
    fpIsZero fpFormat64 (signedDisparity64 (BitVec.ofNat 16 i.val)) = true →
    signedDisparity64 (BitVec.ofNat 16 i.val) = 0 := by
  native_decide

theorem caller_minimum_compare (d m : Fin 65536) :
    fpEq64 (signedDisparity64 (BitVec.ofNat 16 m.val))
      (signedDisparity64 (BitVec.ofNat 16 d.val)) = decide (d=m) := by
  have hd := signed_disparity_value d
  have hm := signed_disparity_value m
  unfold fpEq64 fpEq
  rw [fpIsNaN_false _ _ hd,fpIsNaN_false _ _ hm]
  simp only [Bool.not_false,Bool.true_and]
  have H : signedDisparity64 (BitVec.ofNat 16 m.val) = signedDisparity64 (BitVec.ofNat 16 d.val) ↔ d=m := by
    constructor
    · intro h
      rw [h,hd] at hm
      have hv : ((BitVec.ofNat 16 d.val).toInt : Rat) = ((BitVec.ofNat 16 m.val).toInt : Rat) :=
        Option.some.inj hm
      have hi := Rat.intCast_inj.mp hv
      have hb := BitVec.eq_of_toInt_eq hi
      apply Fin.ext
      have he := congrArg BitVec.toNat hb
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt m.isLt] using he
    · intro h
      subst m
      rfl
  let a := signedDisparity64 (BitVec.ofNat 16 m.val)
  let b := signedDisparity64 (BitVec.ofNat 16 d.val)
  change (fpIsZero fpFormat64 a && fpIsZero fpFormat64 b || (a == b)) = decide (d=m)
  by_cases h : d=m
  · have he : a=b := H.mpr h
    rw [he,show (b == b) = true by simp,h]
    simp
  · have hn : (a == b) = false := by
      exact Bool.eq_false_iff.mpr (fun e => h (H.mp (beq_iff_eq.mp e)))
    rw [hn]
    simp only [Bool.or_false,h,decide_false]
    cases hd0 : fpIsZero fpFormat64 b <;>
      cases hm0 : fpIsZero fpFormat64 a <;> try rfl
    exact False.elim (h (H.mp ((signed_disparity_zero m hm0).trans (signed_disparity_zero d hd0).symm)))

/-- FCMP equality on exactly represented signed disparities. -/
theorem caller_minimum_flag (d m : Fin 65536) :
    (evalFpCmp64 false (signedDisparity64 (BitVec.ofNat 16 m.val))
      (signedDisparity64 (BitVec.ofNat 16 d.val))).z = decide (d=m) := by
  rw [show (evalFpCmp64 false (signedDisparity64 (BitVec.ofNat 16 m.val))
    (signedDisparity64 (BitVec.ofNat 16 d.val))).z =
    fpEq64 (signedDisparity64 (BitVec.ofNat 16 m.val)) (signedDisparity64 (BitVec.ofNat 16 d.val)) by
      unfold evalFpCmp64 fpCmp
      have H1 := fpIsNaN_false _ _ (signed_disparity_value d)
      have H2 := fpIsNaN_false _ _ (signed_disparity_value m)
      rw [H1,H2]
      simp only [Bool.false_or,Bool.false_eq_true,ite_false]
      unfold fpEq64
      split <;> simp_all <;> split <;> rfl]
  exact caller_minimum_compare d m

/-- The caller's unsigned subtract-and-compare guard is equivalent to the
signed range test for every sign-extended short, including wraparound. -/
theorem caller_fallback_range : ∀ d : Fin 65536,
    decide (4080#32 < (BitVec.ofNat 16 d.val).signExtend 32 - 16#32) =
      decide (¬ (16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096)) := by
  native_decide

theorem caller_w_range : ∀ d : Fin 65536,
    decide (((BitVec.ofNat 16 d.val).signExtend 32 - 16#32).truncate 16 < 4081#16) =
      decide (16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096) := by
  native_decide

/-- The unsigned conversions in the guarded fast denominator are equivalent
to the signed source conversions exactly on the admitted range. -/
theorem caller_unsigned_conversions : ∀ d : Fin 65536,
    16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
    evalIntToFp64_32 true ((BitVec.ofNat 16 d.val).signExtend 32) = signedDisparity64 (BitVec.ofNat 16 d.val) ∧
    fpMul32 (evalIntToFp32_32 true ((BitVec.ofNat 16 d.val).signExtend 32)) 0x3f200000 =
      specializedDenominator32 (BitVec.ofNat 16 d.val) := by
  native_decide

end StereoApprox.Canonical
