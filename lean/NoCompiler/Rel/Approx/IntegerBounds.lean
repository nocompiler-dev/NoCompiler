import Std

/-!
Integer interval contracts for quantized min-plus dynamic programs.
These facts concern mathematical integers (no wrapping or saturation).
They can be composed with a machine-code theorem establishing a lane update
and with explicit range invariants for a concrete representation.
-/
namespace NoCompiler.Rel.Approx.IntegerBounds

def Within (lo hi exact approx : Int) : Prop :=
  lo ≤ approx - exact ∧ approx - exact ≤ hi

theorem min_within {lo hi a b a' b' : Int}
    (ha : Within lo hi a a') (hb : Within lo hi b b') :
    Within lo hi (min a b) (min a' b') := by
  unfold Within at *
  omega

theorem add_within {lo hi lo' hi' a b a' b' : Int}
    (ha : Within lo hi a a') (hb : Within lo' hi' b b') :
    Within (lo+lo') (hi+hi') (a+b) (a'+b') := by
  unfold Within at *
  omega

def min4 (a b c d : Int) : Int := min (min a b) (min c d)

theorem min4_within {lo hi a b c d a' b' c' d' : Int}
    (ha : Within lo hi a a') (hb : Within lo hi b b')
    (hc : Within lo hi c c') (hd : Within lo hi d d') :
    Within lo hi (min4 a b c d) (min4 a' b' c' d') :=
  min_within (min_within ha hb) (min_within hc hd)

/-- Normalized min-plus SGM recurrence. Missing neighbours must be handled
    by a sentinel that is at least the global-minimum plus P2. -/
def step (cost cur prev next m p1 p2 : Int) : Int :=
  cost + min4 cur (prev+p1) (next+p1) (m+p2) - m

theorem step_range {cost cur prev next m p1 p2 : Int}
    (_hc : 0 ≤ cost) (hcur : m ≤ cur) (hp : m ≤ prev)
    (hn : m ≤ next) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) :
    cost ≤ step cost cur prev next m p1 p2 ∧
    step cost cur prev next m p1 p2 ≤ cost+p2 := by
  unfold step min4
  omega

/-- A single path error interval. The range for the previous minimum is
    identical to the range for previous lane errors, including translated
    boundary candidates. The penalties themselves are unchanged. -/
theorem step_within {lo hi δ c c' a a' b b' n n' m m' p1 p2 : Int}
    (hcost : Within (-δ) δ c c')
    (ha : Within lo hi a a') (hb : Within lo hi b b')
    (hn : Within lo hi n n') (hm : Within lo hi m m') :
    Within (lo-hi-δ) (hi-lo+δ) (step c a b n m p1 p2) (step c' a' b' n' m' p1 p2) := by
  have hb' : Within lo hi (b+p1) (b'+p1) := by unfold Within at *; omega
  have hn' : Within lo hi (n+p1) (n'+p1) := by unfold Within at *; omega
  have hm' : Within lo hi (m+p2) (m'+p2) := by unfold Within at *; omega
  have h := min4_within ha hb' hn' hm'
  unfold Within step at *
  omega

/-- Difference between two corrected candidate lanes. The normalization
    subtracts the same previous minimum from every output lane, so it cancels
    in this comparison. Adding back each exact unary-cost residual removes
    its contribution to the certificate. -/
theorem corrected_pair_span {lo hi c c' e e' a a' b b' n n'
    u u' v v' w w' m m' p1 p2 : Int}
    (ha : Within lo hi a a') (hb : Within lo hi b b') (hn : Within lo hi n n')
    (hu : Within lo hi u u') (hv : Within lo hi v v') (hw : Within lo hi w w')
    (hm : Within lo hi m m') :
    Within (lo-hi) (hi-lo)
      (step c a b n m p1 p2 - step e u v w m p1 p2)
      ((step c' a' b' n' m' p1 p2 + (c-c')) -
       (step e' u' v' w' m' p1 p2 + (e-e'))) := by
  have hb' : Within lo hi (b+p1) (b'+p1) := by unfold Within at *; omega
  have hn' : Within lo hi (n+p1) (n'+p1) := by unfold Within at *; omega
  have hv' : Within lo hi (v+p1) (v'+p1) := by unfold Within at *; omega
  have hw' : Within lo hi (w+p1) (w'+p1) := by unfold Within at *; omega
  have hm' : Within lo hi (m+p2) (m'+p2) := by unfold Within at *; omega
  have h1 := min4_within ha hb' hn' hm'
  have h2 := min4_within hu hv' hw' hm'
  unfold Within step at *
  omega

/-- The span grows by at most the range of the unary-cost rounding errors.
    The normalization offset does not double the span. -/
theorem uncorrected_pair_span {E rlo rhi x y x' y' rx ry : Int}
    (h : Within (-E) E (x-y) ((x'+rx)-(y'+ry)))
    (hx : rlo ≤ rx ∧ rx ≤ rhi) (hy : rlo ≤ ry ∧ ry ≤ rhi) :
    Within (-(E+rhi-rlo)) (E+rhi-rlo) (x-y) (x'-y') := by
  unfold Within at *
  omega

theorem corrected_margin {E a b a' b' ra rb : Int}
    (h : Within (-E) E (b-a) ((b'+rb)-(a'+ra)))
    (gap : a'+ra+E < b'+rb) : a < b := by
  unfold Within at h
  omega

/-- Exact unary-cost range certificate, independent of path history. -/
theorem unary_margin {cBest cOther best other P : Int}
    (hb : cBest ≤ best ∧ best ≤ cBest+P)
    (ho : cOther ≤ other ∧ other ≤ cOther+P)
    (gap : cBest+P < cOther) : best < other := by omega

/-- The coarse bound from normalization is independent of path length. -/
theorem range_error {δ c c' a a' b b' n n' m m' p1 p2 : Int}
    (hcost : Within (-δ) δ c c')
    (h : c ≤ step c a b n m p1 p2 ∧ step c a b n m p1 p2 ≤ c+p2)
    (h' : c' ≤ step c' a' b' n' m' p1 p2 ∧ step c' a' b' n' m' p1 p2 ≤ c'+p2) :
    Within (-(p2+δ)) (p2+δ) (step c a b n m p1 p2) (step c' a' b' n' m' p1 p2) := by
  unfold Within at *
  omega

/-- Strict approximate winner gap >2E certifies the exact unique winner. -/
theorem margin {E exactBest exactOther approxBest approxOther : Int}
    (hb : Within (-E) E exactBest approxBest)
    (ho : Within (-E) E exactOther approxOther)
    (gap : approxBest + 2*E < approxOther) : exactBest < exactOther := by
  unfold Within at *
  omega

theorem winner {n : Nat} (exact approx : Fin n → Int) (best : Fin n) (E : Int)
    (bounds : ∀ i, Within (-E) E (exact i) (approx i))
    (gap : ∀ i, i ≠ best → approx best + 2*E < approx i) :
    ∀ i, i ≠ best → exact best < exact i := by
  intro i hi
  exact margin (bounds best) (bounds i) (gap i hi)

/-- Sum of three directional costs. -/
theorem sum3 {E a b c a' b' c' : Int}
    (ha : Within (-E) E a a') (hb : Within (-E) E b b') (hc : Within (-E) E c c') :
    Within (-(3*E)) (3*E) (a+b+c) (a'+b'+c') := by
  unfold Within at *
  omega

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

theorem max_within {lo hi a b a' b' : Int}
    (ha : Within lo hi a a') (hb : Within lo hi b b') :
    Within lo hi (max a b) (max a' b') := by
  unfold Within at *
  omega

/-- Zero-based order statistic with a sentinel above all admissible entries.
    For a cons list the kth element is either the old kth, or the maximum
    of the new element and old (k-1)th. This min/max recurrence permits a
    direct error proof, including the median of nine at rank four. -/
def orderStat (sentinel : Int) : List Int → Nat → Int
  | [], _ => sentinel
  | a::as, 0 => min a (orderStat sentinel as 0)
  | a::as, k+1 => min (orderStat sentinel as (k+1)) (max a (orderStat sentinel as k))

inductive Pointwise (P : Int → Int → Prop) : List Int → List Int → Prop
  | nil : Pointwise P [] []
  | cons {x y : Int} {xs ys : List Int} : P x y → Pointwise P xs ys →
      Pointwise P (x::xs) (y::ys)

theorem orderStat_within {E sentinel : Int} (hE : 0 ≤ E)
    {xs ys : List Int} (h : Pointwise (Within (-E) E) xs ys) :
    ∀ k, Within (-E) E (orderStat sentinel xs k) (orderStat sentinel ys k) := by
  induction h with
  | nil =>
    intro k
    simp [orderStat, Within, hE]
  | cons hhead htail ih =>
    intro k
    cases k with
    | zero => exact min_within hhead (ih 0)
    | succ k => exact min_within (ih (k+1)) (max_within hhead (ih k))

theorem median9_within {E sentinel : Int} (hE : 0 ≤ E)
    {xs ys : List Int} (h : Pointwise (Within (-E) E) xs ys) :
    Within (-E) E (orderStat sentinel xs 4) (orderStat sentinel ys 4) :=
  orderStat_within hE h 4

end NoCompiler.Rel.Approx.IntegerBounds
