import NoCompiler.Rel.Approx.IntegerBounds
import StereoSubpixelBounds
import Std.Tactic.BVDecide

/-! Arithmetic contract for the actual opt-in 3WAY byte-state aggregation.
The range hypothesis on the raw cost is justified by the pinned grayscale BT
and 5x5 box sums. The theorem does not model the OpenCV machine-code loops,
uniqueness check, subpixel interpolation, or left-right consistency. -/
namespace StereoIntegrated
open NoCompiler.Rel.Approx.IntegerBounds

def min8 (a b : BitVec 8) := if a < b then a else b
def min16 (a b : BitVec 16) := if a < b then a else b
def sat8 (a b : BitVec 8) : BitVec 8 :=
  let sum := a.zeroExtend 9+b.zeroExtend 9
  if sum > 255 then 255 else sum.truncate 8

def byteStep (c a b n m : BitVec 8) : BitVec 8 :=
  c + (min8 (min8 a (sat8 m 50)) (sat8 (min8 b n) 13) - m)

def wideStep (c a b n m : BitVec 8) : BitVec 16 :=
  c.zeroExtend 16 + (min16 (min16 (a.zeroExtend 16) (m.zeroExtend 16+50))
    (min16 (b.zeroExtend 16) (n.zeroExtend 16)+13) - m.zeroExtend 16)

/-- Includes the missing-disparity sentinel 255 for either neighbor and the
saturating `minimum+50` cap. In-range lanes never overflow or underflow. -/
theorem byte_step (c a b n m : BitVec 8)
    (hc : c ≤ 195) (ha : a ≤ 245) (hm : m ≤ a)
    (hb : m ≤ b) (hn : m ≤ n) :
    (byteStep c a b n m).zeroExtend 16 = wideStep c a b n m ∧
      byteStep c a b n m ≤ 245 := by
  unfold byteStep wideStep sat8 min8 min16
  bv_decide

/-- Exact scaled sum of three byte-state lanes, fitting signed 16 bits. -/
theorem scaled_sum (l t r : BitVec 8) (hl : l ≤ 245) (ht : t ≤ 245) (hr : r ≤ 245) :
    let result := ((l.zeroExtend 16+t.zeroExtend 16+r.zeroExtend 16) <<< 4)
    result ≤ 11760 ∧ result.zeroExtend 32 = 16*(l.zeroExtend 32+t.zeroExtend 32+r.zeroExtend 32) := by
  dsimp
  bv_decide

/-- 5x5 grayscale Birchfield-Tomasi block cost: clipped derivative <=62,
quarter-intensity difference <=63, so unary <=3125. -/
theorem quantization_range (c : Int) (hc : 0 ≤ c ∧ c ≤ 3125) :
    0 ≤ c/16 ∧ c/16 ≤ 195 ∧ Within (-15) 0 c (16*(c/16)) := by
  unfold Within
  omega

/-- The penalty P1 changes from 200 to 208; the range bound only needs P2
unchanged (50 byte units = 800 original units). No growing recurrence error
is assumed. This bound applies even if path histories diverge. -/
theorem scaled_path_error {c exact approx : Int}
    (hc : 0 ≤ c ∧ c ≤ 3125)
    (he : c ≤ exact ∧ exact ≤ c+800)
    (ha : c/16 ≤ approx ∧ approx ≤ c/16+50) :
    Within (-815) 815 exact (16*approx) := by
  have q := quantization_range c hc
  unfold Within at *
  omega

/-- For three directions a strict scaled margin above 4890 implies that the
approximate winner is the unique exact winner, regardless of path history. -/
theorem three_direction_margin {a b c d e f a' b' c' d' e' f' : Int}
    (ha : Within (-815) 815 a a') (hb : Within (-815) 815 b b')
    (hc : Within (-815) 815 c c') (hd : Within (-815) 815 d d')
    (he : Within (-815) 815 e e') (hf : Within (-815) 815 f f')
    (gap : a'+b'+c'+4890 < d'+e'+f') : a+b+c < d+e+f := by
  have h1 := sum3 ha hb hc
  have h2 := sum3 hd he hf
  exact margin h1 h2 (by omega)

/-- A unary gap above P2 certifies the exact three-direction winner through
all possible admissible directional histories. -/
theorem three_direction_unary {u v a b c d e f : Int}
    (ha : u ≤ a ∧ a ≤ u+800) (hb : u ≤ b ∧ b ≤ u+800) (hc : u ≤ c ∧ c ≤ u+800)
    (hd : v ≤ d ∧ d ≤ v+800) (he : v ≤ e ∧ e ≤ v+800) (hf : v ≤ f ∧ f ≤ v+800)
    (gap : u+800 < v) : a+b+c < d+e+f := by omega

end StereoIntegrated

#print axioms StereoIntegrated.byte_step
#print axioms StereoIntegrated.scaled_sum
#print axioms StereoIntegrated.scaled_path_error
#print axioms StereoIntegrated.three_direction_margin
#print axioms StereoIntegrated.three_direction_unary

namespace StereoIntegrated
open NoCompiler.Rel.Approx.IntegerBounds Stereo.Subpixel

/-- Removing a common factor of 16 preserves the integer SIMD uniqueness
threshold. The denominator is positive for uniqueness ratios in [0,99]. -/
theorem scale_threshold (a m k : Int) (hk : 0 < k) :
    16*a ≤ (100*(16*m))/k ↔ a ≤ (100*m)/k := by
  rw [Int.le_ediv_iff_mul_le hk, Int.le_ediv_iff_mul_le hk, Int.mul_assoc]
  omega

/-- The scaled SIMD threshold and its inclusive upper sentinel fit a signed
16-bit lane for `uniquenessRatio <= 64` (denominator >=36). -/
theorem scale_threshold_range (m k : Int) (hm : 0 ≤ m ∧ m ≤ 735) (hk : 36 ≤ k) :
    (100*(16*m))/k + 1 ≤ 32767 := by
  have h := Int.ediv_le_of_le_mul (show 0 < k by omega)
    (show 100*(16*m) ≤ 32766*k by omega)
  omega

private theorem trunc_scale (n d : Int) (_hd : 0 < d) :
    truncDiv (16*n) (16*d) = truncDiv n d := by
  unfold truncDiv
  by_cases h : n < 0
  · have h' : 16*n < 0 := by omega
    rw [ite_eq_left h', ite_eq_left h]
    have he : -(16*n) = 16*(-n) := by omega
    rw [he, Int.mul_ediv_mul_of_pos _ _ (by decide : (0:Int)<16)]
  · have h' : ¬16*n < 0 := by omega
    rw [ite_eq_right h', ite_eq_right h, Int.mul_ediv_mul_of_pos _ _ (by decide : (0:Int)<16)]

/-- Both interpolation formulas retain their correction when an exact common
cost scale is removed, including zero-curvature minima. -/
theorem scale_subpixel (l c r : Int) (hl : c ≤ l) (hr : c ≤ r) :
    let den := max (l+r-2*c) 1
    let den16 := max (16*l+16*r-2*(16*c)) 1
    truncDiv (16*(16*l-16*r)+den16) (2*den16) = truncDiv (16*(l-r)+den) (2*den) ∧
    subpixelBucket (16*(16*l-16*r)+den16) (2*den16) = subpixelBucket (16*(l-r)+den) (2*den) := by
  dsimp
  by_cases hz : l+r-2*c=0
  · have h1 : l=c := by omega
    have h2 : r=c := by omega
    subst l; subst r
    have h3 : c+c-2*c=0 := by omega
    have h4 : 16*c+16*c-2*(16*c)=0 := by omega
    rw [h3,h4]
    simp [truncDiv, subpixelBucket]
  · have hpos : 0 < l+r-2*c := by omega
    have h1 : max (l+r-2*c) 1 = l+r-2*c := by omega
    have h2 : max (16*l+16*r-2*(16*c)) 1 = 16*(l+r-2*c) := by omega
    rw [h1,h2]
    have hn : 16*(16*l-16*r)+16*(l+r-2*c) = 16*(16*(l-r)+(l+r-2*c)) := by omega
    have hd : 2*(16*(l+r-2*c)) = 16*(2*(l+r-2*c)) := by omega
    rw [hn,hd]
    constructor
    · exact trunc_scale _ _ (by omega)
    · unfold subpixelBucket
      repeat' split <;> omega

end StereoIntegrated
#print axioms StereoIntegrated.scale_threshold
#print axioms StereoIntegrated.scale_subpixel

#print axioms StereoIntegrated.scale_threshold_range

namespace StereoIntegrated
open NoCompiler.Rel.Approx.IntegerBounds

/-- Pairwise error spread after rounding P1 from 200 to 208. The terms passed
here are the four transition candidates (including penalty, with absent
neighbors replaced by the cap). The prior errors lie in [lo,hi], and adding
8 to the rounded P1 candidate widens the upper endpoint by at most 8.
Normalization and unary residual correction cancel in the pair difference. -/
theorem corrected_candidate_span {lo hi a b c d e f g h a' b' c' d' e' f' g' h' : Int}
    (ha : Within lo (hi+8) a a') (hb : Within lo (hi+8) b b')
    (hc : Within lo (hi+8) c c') (hd : Within lo (hi+8) d d')
    (he : Within lo (hi+8) e e') (hf : Within lo (hi+8) f f')
    (hg : Within lo (hi+8) g g') (hh : Within lo (hi+8) h h') :
    Within (-(hi-lo+8)) (hi-lo+8)
      (min4 a b c d-min4 e f g h) (min4 a' b' c' d'-min4 e' f' g' h') := by
  have h1:=min4_within ha hb hc hd
  have h2:=min4_within he hf hg hh
  unfold Within at *
  omega

/-- A rounded P1 candidate contributes at most 8 additional one-sided error. -/
theorem rounded_penalty {lo hi x x' : Int} (hx : Within lo hi x x') :
    Within lo (hi+8) (x+200) (x'+208) := by unfold Within at *; omega

/-- Three-path corrected margin: prior directional spreads plus three
rounding-penalty increments of 8 certify a strict exact winner. -/
theorem corrected_three_margin {s1 s2 s3 a b c a' b' c' : Int}
    (h1 : Within (-(s1+8)) (s1+8) a a')
    (h2 : Within (-(s2+8)) (s2+8) b b')
    (h3 : Within (-(s3+8)) (s3+8) c c')
    (gap : s1+s2+s3+24 < a'+b'+c') : 0 < a+b+c := by
  unfold Within at *; omega

/-- Any individual path errors in [-815,815] imply pairwise spread <=1630,
providing a cap on the propagated certificate. -/
theorem spread_cap {a b a' b' : Int} (ha : Within (-815) 815 a a')
    (hb : Within (-815) 815 b b') : Within (-1630) 1630 (a-b) (a'-b') := by
  unfold Within at *; omega

end StereoIntegrated
#print axioms StereoIntegrated.corrected_candidate_span
#print axioms StereoIntegrated.rounded_penalty
#print axioms StereoIntegrated.corrected_three_margin
#print axioms StereoIntegrated.spread_cap

namespace StereoIntegrated

/-- Birchfield-Tomasi interval cost from the pinned grayscale code. If the
pixel and half-pixel bounds are in [0,M], either directed distance is in
[0,M], as is the minimum. The clip table and raw byte inputs instantiate M. -/
def bt (u v u0 u1 v0 v1 : Int) : Int :=
    min (max (max 0 (u-v1)) (v0-u)) (max (max 0 (v-u1)) (u0-v))

theorem bt_range {M u v u0 u1 v0 v1 : Int}
    (hu : 0 ≤ u ∧ u ≤ M) (hv : 0 ≤ v ∧ v ≤ M)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ M) (hu1 : 0 ≤ u1 ∧ u1 ≤ M)
    (hv0 : 0 ≤ v0 ∧ v0 ≤ M) (hv1 : 0 ≤ v1 ∧ v1 ≤ M) :
    0 ≤ bt u v u0 u1 v0 v1 ∧ bt u v u0 u1 v0 v1 ≤ M := by unfold bt; omega

theorem gray_bt_range {deriv intensity : Int}
    (hd : 0 ≤ deriv ∧ deriv ≤ 62) (hi : 0 ≤ intensity ∧ intensity ≤ 255) :
    0 ≤ deriv+intensity/4 ∧ deriv+intensity/4 ≤ 125 := by omega

theorem unary_sum_range (costs : List Int) (hc : ∀ c ∈ costs, 0 ≤ c ∧ c ≤ 125) :
    0 ≤ costs.sum ∧ costs.sum ≤ 125*(costs.length : Int) := by
  induction costs with
  | nil => simp
  | cons a rest ih =>
    have ha:=hc a (by simp)
    have hrest:=ih (by intro c h; exact hc c (by simp [h]))
    simp only [List.sum_cons, List.length_cons, Int.natCast_succ]
    omega

theorem raw_5x5_bound (costs : List Int) (hlen : costs.length=25)
    (hc : ∀ c ∈ costs, 0 ≤ c ∧ c ≤ 125) :
    800 ≤ costs.sum+800 ∧ costs.sum+800 ≤ 3925 := by
  have h:=unary_sum_range costs hc
  omega

end StereoIntegrated
#print axioms StereoIntegrated.bt_range
#print axioms StereoIntegrated.gray_bt_range
#print axioms StereoIntegrated.raw_5x5_bound

namespace StereoIntegrated

open NoCompiler.Rel.Approx.IntegerBounds
/-- OpenCV's SIMD uniqueness predicate with uniquenessRatio=10 is inclusive. With an unchanged best
index and bounded cost errors, the exact cross-multiplied margin determines
whether every competitor stays on its original side of the threshold. -/
theorem uniqueness_margin {E candidate best candidate' best' : Int}
    (hc : Within (-E) E candidate candidate') (hb : Within (-E) E best best')
    (margin : 90*candidate-100*best < -190*E ∨
      190*E < 90*candidate-100*best) :
    (90*candidate ≤ 100*best ↔ 90*candidate' ≤ 100*best') := by
  unfold Within at hc hb
  omega

/-- A strict exact right-map collision cost margin preserves the winner
under bounded cost errors, provided both candidates address the same map
slot in each implementation. Equal costs and changed indices need separate
conditions. -/
theorem collision_margin {E a b a' b' : Int}
    (ha : Within (-E) E a a') (hb : Within (-E) E b b')
    (gap : 2*E < b-a) : a' < b' := by unfold Within at *; omega

end StereoIntegrated
#print axioms StereoIntegrated.uniqueness_margin
#print axioms StereoIntegrated.collision_margin
