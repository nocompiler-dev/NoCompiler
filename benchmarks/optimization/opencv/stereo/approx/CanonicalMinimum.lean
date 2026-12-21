import CanonicalMath

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP NoCompiler.Rel.Approx
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The measured scalar comparison uses FLT_EPSILON represented in binary64. -/
def epsilon64 : BitVec 64 := 0x3e80000000000000

def keepDepth (d m : BitVec 64) : Bool := fpLt fpFormat64 epsilon64 (fpAbs64 (fpSub64 d m))

/-- On the signed disparity grid, FABD followed by the ordered greater-than
comparison is equivalent to inequality of the disparity values. There is a
strict gap of 1/16 between distinct grid points. -/
theorem minimum_guard (d m : BitVec 64) (x y : Rat)
    (hd : fpVal fpFormat64 d = some x) (hm : fpVal fpFormat64 m = some y)
    (hbound : (x-y).abs ≤ 4096) (hgap : x ≠ y → 1/16 ≤ (x-y).abs) :
    keepDepth d m = decide (x ≠ y) := by
  have hmax : (x-y).abs ≤ maxFin fpFormat64 := Rat.le_trans hbound (by decide +kernel)
  obtain ⟨r,hr,herr⟩ := fpSub_near fpFormat64 (fmtOf_ok true) d m hd hm hmax
  have hsmall : uR fpFormat64 * (x-y).abs + etaR fpFormat64 ≤ 1/1000000000 := by
    have hu : 0 ≤ uR fpFormat64 := Rat.le_of_lt (p2_pos _)
    have H := mul_le_mul_l hbound hu
    have hc : uR fpFormat64 * 4096 + etaR fpFormat64 ≤ 1/1000000000 := by decide +kernel
    exact Rat.le_trans (by grind) hc
  have he := Rat.le_trans herr hsmall
  have hab : fpVal fpFormat64 (fpAbs64 (fpSub64 d m)) = some r.abs := by
    unfold fpAbs64 fpSub64
    rw [fpVal_abs, hr]; rfl
  have hev : fpVal fpFormat64 epsilon64 = some (1/8388608) := by decide +kernel
  unfold keepDepth
  rw [fpLt_val _ _ _ hev hab]
  by_cases h : x = y
  · subst y
    have h' : r.abs ≤ 1/1000000000 := by
      have H : r - (x-x) = r := by grind
      rwa [H] at he
    have hle : r.abs ≤ 1/8388608 := Rat.le_trans h' (by decide +kernel)
    simp [Rat.not_lt.mpr hle]
  · have htri : (x-y).abs ≤ r.abs + 1/1000000000 := by
      have H := abs_sub_tri (x-y) r 0
      have He : (x-y-r).abs = (r-(x-y)).abs := by
        rw [show x-y-r = -(r-(x-y)) by grind, abs_neg']
      rw [He] at H
      grind
    have hs := hgap h
    have hlt : (1/8388608 : Rat) < r.abs := by grind
    simp [h,hlt]

/-- Exhaustive conversion identity for every source signed short. -/
theorem disparity_grid : ∀ i : Fin 65536,
    fpVal fpFormat64 (evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 i.val))) =
      some ((BitVec.ofNat 16 i.val).toInt / (16 : Rat)) := by
  native_decide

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
