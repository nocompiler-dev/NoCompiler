import StereoSubpixelBounds

/-! Conditional OpenCV 3WAY final-selection contracts. Even a certified integer
argmin does not imply a certified consistency mask: cost margins, subpixel
sign/zero and right-map collision decisions all matter. -/
namespace StereoIntegrated.Selection
open NoCompiler.Rel.Approx.IntegerBounds Stereo.Subpixel

def curvature (l c r : Int) : Int := max (l+r-2*c) 1
def numerator (l c r : Int) : Int := 16*(l-r)+curvature l c r
def divisor (l c r : Int) : Int := 2*curvature l c r

/-- Each lane's total-cost error <=E bounds the clamped curvature by 4E,
interpolation numerator by 36E and divisor by 8E. -/
theorem interpolation_error {E l c r l' c' r' : Int}
    (hl : Within (-E) E l l') (hc : Within (-E) E c c') (hr : Within (-E) E r r') :
    Within (-36*E) (36*E) (numerator l c r) (numerator l' c' r') ∧
    Within (-8*E) (8*E) (divisor l c r) (divisor l' c' r') := by
  unfold Within at *
  unfold numerator divisor curvature
  omega

/-- Strict 44E margins around the two integer-division sign thresholds ensure
the exact and approximate correction have the same sign/zero classification.
This condition is sufficient, not necessary; near ties remain uncertain. -/
theorem bucket_margin {E n d n' d' : Int}
    (_hE : 0 ≤ E) (hd : 0 < d) (_hd' : 0 < d')
    (hn : Within (-36*E) (36*E) n n') (hdiv : Within (-8*E) (8*E) d d')
    (margin : 44*E < n-d ∨ n+d < -44*E ∨ (n-d < -44*E ∧ 44*E < n+d)) :
    subpixelBucket n d = subpixelBucket n' d' := by
  unfold Within at *
  unfold subpixelBucket
  repeat' split <;> omega

/-- Same integer winner (a center minimum) on both sides plus threshold
margins retains its two integer candidates used in the pseudo-LRC check. -/
theorem keep_floor_ceil {E l c r l' c' r' integer : Int}
    (hE : 0 ≤ E) (hlc : c ≤ l) (hrc : c ≤ r) (hlc' : c' ≤ l') (hrc' : c' ≤ r')
    (hl : Within (-E) E l l') (hc : Within (-E) E c c') (hr : Within (-E) E r r')
    (margin : 44*E < numerator l c r-divisor l c r ∨ numerator l c r+divisor l c r < -44*E ∨
      (numerator l c r-divisor l c r < -44*E ∧ 44*E < numerator l c r+divisor l c r)) :
    let a := 16*integer+truncDiv (numerator l c r) (divisor l c r)
    let b := 16*integer+truncDiv (numerator l' c' r') (divisor l' c' r')
    a/16 = b/16 ∧ (a+15)/16 = (b+15)/16 := by
  dsimp
  have hd : 0 < divisor l c r := by unfold divisor curvature; omega
  have hd' : 0 < divisor l' c' r' := by unfold divisor curvature; omega
  have hbound := interpolation_error hl hc hr
  have hbucket := bucket_margin hE hd hd' hbound.1 hbound.2 margin
  have ha : -7 ≤ truncDiv (numerator l c r) (divisor l c r) ∧
      truncDiv (numerator l c r) (divisor l c r) ≤ 8 := subpixel_range hlc hrc
  have hb : -7 ≤ truncDiv (numerator l' c' r') (divisor l' c' r') ∧
      truncDiv (numerator l' c' r') (divisor l' c' r') ≤ 8 := subpixel_range hlc' hrc'
  have hclass := subpixel_bucket hd ha
  have hclass' := subpixel_bucket hd' hb
  have hz : truncDiv (numerator l c r) (divisor l c r)=0 ↔ truncDiv (numerator l' c' r') (divisor l' c' r')=0 := by
    rw [hclass.2.1,hclass'.2.1,hbucket]
  have hs : truncDiv (numerator l c r) (divisor l c r)<0 ↔ truncDiv (numerator l' c' r') (divisor l' c' r')<0 := by
    rw [hclass.2.2,hclass'.2.2,hbucket]
  omega

/-- The actual pseudo-LRC rejection predicate, expressed over integer floor
and ceiling candidates and an integer-valued right disparity map. -/
def rejects (width minD diff x down up : Int) (right : Int → Int) : Prop :=
    0 ≤ x-down ∧ x-down < width ∧ minD ≤ right (x-down) ∧ diff < (right (x-down)-down).natAbs ∧
    0 ≤ x-up ∧ x-up < width ∧ minD ≤ right (x-up) ∧ diff < (right (x-up)-up).natAbs

/-- Unchanged right-map decisions and integer candidates imply the same LRC
classification. The collision-margin theorem supplies one sufficient rank
condition for the right map, with unchanged winners and uniqueness decisions. -/
theorem lrc_stable (width minD diff x a b : Int) (right right' : Int → Int)
    (hf : a/16=b/16) (hc : (a+15)/16=(b+15)/16) (hmap : ∀ i, right i=right' i) :
    rejects width minD diff x (a/16) ((a+15)/16) right ↔
      rejects width minD diff x (b/16) ((b+15)/16) right' := by
  simp [rejects,hf,hc,hmap]

end StereoIntegrated.Selection
#print axioms StereoIntegrated.Selection.interpolation_error
#print axioms StereoIntegrated.Selection.bucket_margin
#print axioms StereoIntegrated.Selection.keep_floor_ceil
#print axioms StereoIntegrated.Selection.lrc_stable
