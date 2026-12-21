import CanonicalInput

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP NoCompiler.Rel.Approx
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem axis_index_val : ∀ i : Fin 2592,
    fpVal fpFormat32 (evalIntToFp32_32 true (BitVec.ofNat 32 i.val)) = some i.val := by
  native_decide
private theorem axis_center_val : ∀ i : Fin 2593,
    fpVal fpFormat32 (center32 i.val) = some (i.val / (2 : Rat)) := by
  native_decide

/-- The caller's FP32 axis is finite and remains finite on widening, including
both sides of the image center. -/
theorem axis_finite (width : Fin 2593) (pixel : Fin 2592) :
    Finite64 (evalFpCvt32To64 (axis32 width.val pixel.val)) := by
  have hi := axis_index_val pixel
  have hc := axis_center_val width
  have hp : (pixel.val : Rat) ≤ 2592 := by exact_mod_cast Nat.le_of_lt pixel.isLt
  have hw : (width.val : Rat) ≤ 2593 := by exact_mod_cast Nat.le_of_lt width.isLt
  have hp0 : 0 ≤ (pixel.val : Rat) := by exact_mod_cast Nat.zero_le _
  have hw0 : 0 ≤ (width.val : Rat) := by exact_mod_cast Nat.zero_le _
  have hbound : ((pixel.val : Rat)-width.val/2).abs ≤ 2593 := by rw [abs_le_iff]; constructor <;> grind
  have hmax : ((pixel.val : Rat)-width.val/2).abs ≤ maxFin fpFormat32 := Rat.le_trans hbound (by decide +kernel)
  obtain ⟨r,hr,he⟩ := fpSub_near fpFormat32 (fmtOf_ok false) _ _ hi hc hmax
  have hrb : r.abs ≤ 2594 := by
    have hu : 0 ≤ uR fpFormat32 := Rat.le_of_lt (p2_pos _)
    have H := mul_le_mul_l hbound hu
    have hc : uR fpFormat32 * 2593 + etaR fpFormat32 ≤ 1 := by decide +kernel
    have small : (r-((pixel.val : Rat)-width.val/2)).abs ≤ 1 := Rat.le_trans he (Rat.le_trans (by grind) hc)
    have H' := abs_le_add small hbound
    grind
  have hr' : fpVal fpFormat32 (axis32 width.val pixel.val) = some r := hr
  obtain ⟨v,hv,_⟩ := fpConvert_near fpFormat32 fpFormat64 (fmtOf_ok true) _ hr'
    (Rat.le_trans hrb (by decide +kernel))
  exact ⟨v,hv⟩

/-- Neither the widened finite numerator nor the reciprocal of any signed
short disparity is an incoming NaN; zero disparity yields infinity. -/
private theorem ordered_inputs (a : BitVec 64) (ha : Finite64 a) (d : Fin 65536) :
    let r := evalFp2Op64 1 0x3ff0000000000000 (fallbackDenominator64 (BitVec.ofNat 16 d.val))
    processNaNs2 fpFormat64 a r = none ∧ processNaNs2 fpFormat64 r a = none := by
  dsimp only
  obtain ⟨v,hav⟩ := ha
  let r := evalFp2Op64 1 0x3ff0000000000000 (fallbackDenominator64 (BitVec.ofNat 16 d.val))
  have hc : (fpVal fpFormat64 r).isSome = true ∨ r = 0x7ff0000000000000 := reciprocal_classification d
  change processNaNs2 fpFormat64 a r = none ∧ processNaNs2 fpFormat64 r a = none
  rcases hc with h | h
  · cases hv : fpVal fpFormat64 r with
    | none => rw [hv] at h; contradiction
    | some z => exact ⟨processNaNs2_none _ _ _ hav hv,processNaNs2_none _ _ _ hv hav⟩
  · rw [h]
    unfold processNaNs2
    cases hv : fpFormat64.unpackFp a <;> simp [fpVal,hv,valU] at hav
    all_goals try exact ⟨rfl,rfl⟩
    all_goals simp [hv]

/-- Complete canonical pixel arithmetic, before the final Z missing-value
selection. The reference's narrowed numerators agree with the fast inputs,
and the fallback's operand reversal preserves exact bits even at zero. -/
theorem pixel_coordinate_exact (width height : Fin 2593) (x y : Fin 2592) (d : Fin 65536)
    (hx : x.val < width.val) (hy : y.val < height.val) :
    let X := index64 x.val
    let Y := index64 y.val
    let D := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
    let W := dot X Y D 0 0 0x4024000000000000 0 0
    let Wf := fallbackDenominator64 (BitVec.ofNat 16 d.val)
    standardCoordinate (dot X Y D 0x3ff0000000000000 0 0 (center64 width.val) 0) W =
      evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (axis32 width.val x.val)) (evalFp2Op64 1 0x3ff0000000000000 Wf)) ∧
    standardCoordinate (dot X Y D 0 0x3ff0000000000000 0 (center64 height.val) 0) W =
      evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (axis32 height.val y.val)) (evalFp2Op64 1 0x3ff0000000000000 Wf)) ∧
    standardCoordinate (dot X Y D 0 0 0 0x408f400000000000 0) W =
      evalFpCvt64To32 (fpMul64 0x408f400000000000 (evalFp2Op64 1 0x3ff0000000000000 Wf)) := by
  dsimp only
  have H := canonical_dot_inputs width height x y d hx hy
  dsimp only at H
  rw [H.2.2.2, ← (denominator_exact d).1, (denominator_exact d).2]
  unfold standardCoordinate
  rw [H.1,H.2.1,H.2.2.1]
  have hx' := ordered_inputs _ (axis_finite width x) d
  have hy' := ordered_inputs _ (axis_finite height y) d
  have hz' := ordered_inputs 0x408f400000000000 ⟨1000,by decide +kernel⟩ d
  dsimp only at hx' hy' hz'
  have hz64 : evalFpCvt32To64 0x447a0000 = 0x408f400000000000 := by decide +kernel
  rw [hz64]
  rw [mul_comm_order _ _ hx'.2 hx'.1, mul_comm_order _ _ hy'.2 hy'.1, mul_comm_order _ _ hz'.2 hz'.1]
  exact ⟨rfl,rfl,rfl⟩

/-- The same canonical pixel before the missing-value selection, using the
valid FP64 vector expression. The identity also holds for all short inputs. -/
theorem pixel_fast_coordinate_exact (width height : Fin 2593) (x y : Fin 2592) (d : Fin 65536)
    (hx : x.val < width.val) (hy : y.val < height.val) :
    let X := index64 x.val
    let Y := index64 y.val
    let D := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
    let W := dot X Y D 0 0 0x4024000000000000 0 0
    let Wf := specializedDenominator32 (BitVec.ofNat 16 d.val)
    standardCoordinate (dot X Y D 0x3ff0000000000000 0 0 (center64 width.val) 0) W =
      specializedCoordinate (axis32 width.val x.val) Wf ∧
    standardCoordinate (dot X Y D 0 0x3ff0000000000000 0 (center64 height.val) 0) W =
      specializedCoordinate (axis32 height.val y.val) Wf ∧
    standardCoordinate (dot X Y D 0 0 0 0x408f400000000000 0) W = specializedCoordinate 0x447a0000 Wf := by
  dsimp only
  have H := canonical_dot_inputs width height x y d hx hy
  dsimp only at H
  rw [H.2.2.2, coordinate_exact, coordinate_exact, coordinate_exact, H.1, H.2.1,H.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

/-- Source-level canonical-Q output including the standard floating-point
minimum test and the missing-value depth sentinel. -/
def standardPixel (width height : Nat) (x y : Nat) (d m : BitVec 16) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let X := index64 x
  let Y := index64 y
  let D := evalFpCvt32To64 (disparity32 d)
  let W := dot X Y D 0 0 0x4024000000000000 0 0
  (standardCoordinate (dot X Y D 0x3ff0000000000000 0 0 (center64 width) 0) W,
   standardCoordinate (dot X Y D 0 0x3ff0000000000000 0 (center64 height) 0) W,
   if keepDepth D (evalFpCvt32To64 (disparity32 m)) then
      standardCoordinate (dot X Y D 0 0 0 0x408f400000000000 0) W else 0x461c4000)

/-- Output semantics of the actual source caller, including the placeholder
W for the fast row and exact replacement of all fallback pixels. -/
def fastPixel (width height : Nat) (x y : Nat) (d m : BitVec 16) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let admitted := 16 ≤ d.toInt ∧ d.toInt ≤ 4096 ∧ d ≠ m
  if admitted then
    let W := specializedDenominator32 d
    (specializedCoordinate (axis32 width x) W, specializedCoordinate (axis32 height y) W,
      specializedCoordinate 0x447a0000 W)
  else
    let R := evalFp2Op64 1 0x3ff0000000000000 (fallbackDenominator64 d)
    (evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (axis32 width x)) R),
      evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (axis32 height y)) R),
      if d = m then 0x461c4000 else evalFpCvt64To32 (fpMul64 0x408f400000000000 R))

/-- Exact bit equality of the canonical source pixel for every signed-short
input and minimum, under the benchmark dimensions. The theorem includes
zero denominators, signed zero results, default NaNs and the Z sentinel. -/
theorem pixel_exact (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536)
    (hx : x.val < width.val) (hy : y.val < height.val) :
    standardPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) =
      fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  have he : BitVec.ofNat 16 d.val = BitVec.ofNat 16 m.val ↔ d=m := by
    constructor
    · intro h
      have H := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt m.isLt] at H
      exact Fin.ext H
    · intro h; rw [h]
  unfold standardPixel fastPixel
  dsimp only
  rw [grid_minimum_guard d m]
  by_cases ha : 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096 ∧
      BitVec.ofNat 16 d.val ≠ BitVec.ofNat 16 m.val
  · rw [ite_eq_left ha]
    have hn : d ≠ m := fun hm => ha.2.2 (he.mpr hm)
    have F := pixel_fast_coordinate_exact width height x y d hx hy
    dsimp only at F
    rw [F.1,F.2.1]
    rw [F.2.2]
    simp [hn]
  · rw [ite_eq_right ha]
    have F := pixel_coordinate_exact width height x y d hx hy
    dsimp only at F
    rw [F.1,F.2.1]
    by_cases h : d=m
    · simp [h]
    · have hb : BitVec.ofNat 16 d.val ≠ BitVec.ofNat 16 m.val := fun e => h (he.mp e)
      rw [F.2.2]
      simp [h]

#print axioms pixel_exact
end StereoApprox.Canonical
