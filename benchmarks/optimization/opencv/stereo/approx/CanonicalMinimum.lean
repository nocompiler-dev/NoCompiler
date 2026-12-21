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

end StereoApprox.Canonical
