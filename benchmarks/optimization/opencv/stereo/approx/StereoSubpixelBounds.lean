import NoCompiler.Rel.Approx.IntegerBounds

/-! OpenCV-specific fixed-point interpolation and median-of-nine contracts. -/
namespace Stereo.Subpixel
open NoCompiler.Rel.Approx.IntegerBounds

/-- Truncation toward zero, as in the C++ subpixel interpolation. -/
def truncDiv (n d : Int) : Int := if n < 0 then -((-n)/d) else n/d

def subpixelBucket (n d : Int) : Int :=
  if d ≤ n then 4 else if n ≤ -d then -4 else 0

/-- The correction is bounded when the center is a minimum and the denominator
    is clamped to one. This includes ties, even when both neighbours equal it. -/
theorem subpixel_range {left right center : Int}
    (hl : center ≤ left) (hr : center ≤ right) :
    let den := max (left+right-2*center) 1;
    let n := 16*(left-right)+den;
    -7 ≤ truncDiv n (2*den) ∧ truncDiv n (2*den) ≤ 8 := by
  dsimp
  generalize hden : max (left+right-2*center) 1 = den
  have hd : 0 < den := by omega
  have hnlo : -15*den ≤ 16*(left-right)+den := by omega
  have hnhi : 16*(left-right)+den ≤ 17*den := by omega
  unfold truncDiv
  split
  · rename_i hneg
    have h1 : 0 ≤ (-(16*(left-right)+den))/(2*den) := Int.ediv_nonneg (by omega) (by omega)
    have h2 : (-(16*(left-right)+den))/(2*den) < 8 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  · rename_i hpos
    have h1 : 0 ≤ (16*(left-right)+den)/(2*den) := Int.ediv_nonneg (by omega) (by omega)
    have h2 : (16*(left-right)+den)/(2*den) < 9 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega

/-- Under the valid argmin condition, the bucket estimate has at most four
    fixed-point units of error (a quarter pixel), and preserves the sign and
    zero classification of the original correction. -/
theorem subpixel_bucket {n d : Int} (hd : 0 < d)
    (hq : -7 ≤ truncDiv n d ∧ truncDiv n d ≤ 8) :
    Within (-4) 4 (truncDiv n d) (subpixelBucket n d) ∧
    (truncDiv n d = 0 ↔ subpixelBucket n d = 0) ∧
    (truncDiv n d < 0 ↔ subpixelBucket n d < 0) := by
  unfold truncDiv at *
  unfold subpixelBucket Within
  by_cases hn : n < 0
  · have hnot : ¬ d ≤ n := by omega
    simp only [hn, ite_true, hnot, ite_false] at hq ⊢
    by_cases hneg : n ≤ -d
    · have h : 1 ≤ (-n)/d := (Int.le_ediv_iff_mul_le hd).2 (by omega)
      simp [hneg]
      omega
    · have h1 : (-n)/d < 1 := Int.ediv_lt_of_lt_mul hd (by omega)
      have h0 : 0 ≤ (-n)/d := Int.ediv_nonneg (by omega) (by omega)
      simp [hneg]
      omega
  · have hnot : ¬ n ≤ -d := by omega
    simp only [hn, ite_false, hnot] at hq ⊢
    by_cases hpos : d ≤ n
    · have h : 1 ≤ n/d := (Int.le_ediv_iff_mul_le hd).2 (by omega)
      simp [hpos]
      omega
    · have h1 : n/d < 1 := Int.ediv_lt_of_lt_mul hd (by omega)
      have h0 : 0 ≤ n/d := Int.ediv_nonneg (by omega) (by omega)
      simp [hpos]
      omega

/-- The two integer candidates used by the pseudo left-right consistency
    check are exactly preserved when the old and new corrections have
    the same sign/zero class and are within one half pixel. -/
theorem subpixel_floor_ceil {q b : Int}
    (hq : -7 ≤ q ∧ q ≤ 8) (hb : -4 ≤ b ∧ b ≤ 4)
    (hz : q = 0 ↔ b = 0) (hs : q < 0 ↔ b < 0) :
    q/16 = b/16 ∧ (q+15)/16 = (b+15)/16 := by omega

theorem median9_within {E sentinel : Int} (hE : 0 ≤ E)
    {xs ys : List Int} (h : Pointwise (Within (-E) E) xs ys) :
    Within (-E) E (orderStat sentinel xs 4) (orderStat sentinel ys 4) :=
  orderStat_within hE h 4

end Stereo.Subpixel
