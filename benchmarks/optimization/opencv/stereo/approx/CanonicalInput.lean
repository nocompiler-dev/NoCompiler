import CanonicalDot
import CanonicalAxis

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP NoCompiler.Rel.Approx
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Unsigned pixel and row index conversion for the measured standard loop. -/
def index64 (i : Nat) : BitVec 64 := evalIntToFp64_32 true (BitVec.ofNat 32 i)

private theorem index_facts : ∀ i : Fin 2592,
    fpVal fpFormat64 (index64 i.val) = some i.val ∧
    fpFma64 0 0x3ff0000000000000 (index64 i.val) = index64 i.val ∧
    (fpIsZero fpFormat64 (index64 i.val) = true → index64 i.val = 0) := by
  native_decide

/-- Canonical homogeneous coordinates reduce to the actual specialized
caller inputs, including the pre-division FP32 narrowing of X/Y/Z. -/
theorem canonical_dot_inputs (width height : Fin 2593) (x y : Fin 2592) (d : Fin 65536)
    (hx : x.val < width.val) (hy : y.val < height.val) :
    let X := index64 x.val
    let Y := index64 y.val
    let D := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
    evalFpCvt64To32 (dot X Y D 0x3ff0000000000000 0 0 (center64 width.val) 0) = axis32 width.val x.val ∧
    evalFpCvt64To32 (dot X Y D 0 0x3ff0000000000000 0 (center64 height.val) 0) = axis32 height.val y.val ∧
    evalFpCvt64To32 (dot X Y D 0 0 0 0x408f400000000000 0) = 0x447a0000 ∧
    dot X Y D 0 0 0x4024000000000000 0 0 = evalFpCvt32To64 (specializedDenominator32 (BitVec.ofNat 16 d.val)) := by
  dsimp only
  have X := index_facts x
  have Y := index_facts y
  have D := disparity_grid d
  have fx : Finite64 (index64 x.val) := ⟨x.val,X.1⟩
  have fy : Finite64 (index64 y.val) := ⟨y.val,Y.1⟩
  have fd : Finite64 (evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))) := ⟨_,D⟩
  rw [dot_x _ _ _ _ fx fy fd X.2.1 X.2.2, dot_y _ _ _ _ fx fy fd Y.2.1 Y.2.2,
    dot_z _ _ _ fx fy fd, dot_w _ _ _ fx fy]
  exact ⟨axis_exact width x hx, axis_exact height y hy, by decide +kernel, (denominator_exact d).1⟩

/-- Integer disparity equality is the exact condition for the reference's
missing-value selection across the entire signed 16-bit domain. -/
theorem grid_minimum_guard (d m : Fin 65536) :
    keepDepth (evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val)))
      (evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))) = decide (d ≠ m) := by
  let a := (BitVec.ofNat 16 d.val).toInt
  let b := (BitVec.ofNat 16 m.val).toInt
  have ha0 : -32768 ≤ a := BitVec.le_toInt _
  have ha1 : a ≤ 32767 := BitVec.toInt_le
  have hb0 : -32768 ≤ b := BitVec.le_toInt _
  have hb1 : b ≤ 32767 := BitVec.toInt_le
  have ha0r : (-32768 : Rat) ≤ (a : Rat) := by exact Rat.intCast_le_intCast.mpr ha0
  have ha1r : (a : Rat) ≤ 32767 := by exact Rat.intCast_le_intCast.mpr ha1
  have hb0r : (-32768 : Rat) ≤ (b : Rat) := by exact Rat.intCast_le_intCast.mpr hb0
  have hb1r : (b : Rat) ≤ 32767 := by exact Rat.intCast_le_intCast.mpr hb1
  have hbnd : ((a : Rat)/16-(b : Rat)/16).abs ≤ 4096 := by
    rw [abs_le_iff]; constructor <;> grind
  have hgap : (a : Rat)/16 ≠ (b : Rat)/16 → 1/16 ≤ ((a : Rat)/16-(b : Rat)/16).abs := by
    intro h
    have hab : a ≠ b := by intro he; exact h (by rw [he])
    rcases Int.lt_or_gt_of_ne hab with hlt | hgt
    · have hi : a+1 ≤ b := by omega
      have hir : (a : Rat)+1 ≤ (b : Rat) := by exact_mod_cast hi
      rw [abs_of_nonpos (by grind)]
      grind
    · have hi : b+1 ≤ a := by omega
      have hir : (b : Rat)+1 ≤ (a : Rat) := by exact_mod_cast hi
      rw [abs_of_nonneg (by grind)]
      grind
  rw [minimum_guard _ _ _ _ (disparity_grid d) (disparity_grid m) hbnd hgap]
  apply decide_eq_decide.mpr
  constructor
  · intro h he; subst m; exact h rfl
  · intro h he
    have hab : a = b := by
      have : (a : Rat) = (b : Rat) := by grind
      exact Rat.intCast_inj.mp this
    have bv : BitVec.ofNat 16 d.val = BitVec.ofNat 16 m.val := BitVec.eq_of_toInt_eq hab
    have val := congrArg BitVec.toNat bv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt m.isLt] at val
    exact h (Fin.ext val)

end StereoApprox.Canonical
