import NoCompiler.Rel.Approx.Diff

/-!
OpenCV canonical-Q projection and depth error contracts. The reciprocal
arithmetic helpers are local to these range-specific proofs.
-/
namespace StereoApprox
open NoCompiler.Rel.Approx NoCompiler.FP

private theorem reciprocal_mul_error (n inv r out N eR eM : Rat)
    (hn : n.abs ≤ N) (hr : (r-inv).abs ≤ eR)
    (hm : (out-n*r).abs ≤ eM) :
    (out-n*inv).abs ≤ eM+N*eR := by
  have hprod : (n*r-n*inv).abs ≤ N*eR := by
    rw [show n*r-n*inv = n*(r-inv) by grind, abs_mul']
    exact mul_le_mul' hn hr (abs_nonneg' _) (abs_nonneg' _)
  exact Rat.le_trans (abs_sub_tri out (n*r) (n*inv)) (by grind)

/-- If both disparity denominators are at least m>0, the depth error caused
    by disparity error δ is at most |B| δ / m², independently of the
    projection arithmetic error. -/
theorem depth_error (B d d' m δ : Rat)
    (hm : 0 < m) (hd : m ≤ d) (hd' : m ≤ d')
    (hδ : (d-d').abs ≤ δ) :
    (B/d-B/d').abs ≤ B.abs*δ*(m*m)⁻¹ := by
  have hd0 : 0 < d := by grind
  have hd0' : 0 < d' := by grind
  have hprod : m*m ≤ d*d' := mul_le_mul' hd hd' (Rat.le_of_lt hm) (Rat.le_of_lt hm)
  have hinv : (d*d')⁻¹ ≤ (m*m)⁻¹ := inv_anti hprod (Rat.mul_pos (Rat.mul_pos hm hm) (Rat.mul_pos hd0 hd0'))
  have heq : B/d-B/d' = B*(d'-d)*(d*d')⁻¹ := by
    have h1 : d*d⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
    have h2 : d'*d'⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
    have h3 : (d*d')⁻¹=d⁻¹*d'⁻¹ := by rw [Rat.inv_mul_rev, Rat.mul_comm]
    rw [Rat.div_def,Rat.div_def,h3]
    grind
  rw [heq, abs_mul', abs_mul', abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos hd0 hd0')))]
  have hs : (d'-d).abs=(d-d').abs := by
    rw [show d'-d = -(d-d') by grind, abs_neg']
  rw [hs]
  exact mul_le_mul' (mul_le_mul_l hδ (abs_nonneg' _)) hinv
    (Rat.mul_nonneg (abs_nonneg' _) (abs_nonneg' _))
    (Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos hd0 hd0')))

end StereoApprox

namespace StereoApprox
open NoCompiler.Rel.Approx NoCompiler.FP Arm64

/-- Literal IEEE one, in the precision used by a scalar or a vector lane. -/
def fpOne (dbl : Bool) : BitVec (fmtOf dbl).width :=
  match dbl with | false => 0x3f800000#32 | true => 0x3ff0000000000000#64

theorem fpOne_val (dbl : Bool) : fpVal (fmtOf dbl) (fpOne dbl) = some 1 := by
  cases dbl <;> decide +kernel

def reciprocalProductOrdered (dbl reciprocalFirst : Bool) (n w : BitVec (fmtOf dbl).width) : BitVec (fmtOf dbl).width :=
  let r := (fpDiv (fmtOf dbl) .RNE (fpOne dbl) w).1
  if reciprocalFirst then (fpMul (fmtOf dbl) .RNE r n).1 else (fpMul (fmtOf dbl) .RNE n r).1

def reciprocalProduct (dbl : Bool) (n w : BitVec (fmtOf dbl).width) : BitVec (fmtOf dbl).width :=
  reciprocalProductOrdered dbl dbl n w

/-- Both operations are correctly rounded using the machine model's scalar
    FP semantics. The bound covers every finite binary32/64 input satisfying
    these ranges, including cancellation and signed zero. -/
theorem reciprocalProductOrdered_near (dbl reciprocalFirst : Bool) (n w : BitVec (fmtOf dbl).width)
    {N W : Rat} (hn : fpVal (fmtOf dbl) n = some N)
    (hw : fpVal (fmtOf dbl) w = some W)
    (hN : N.abs ≤ 1297) (hW : 9 ≤ W) :
    ∃ out, fpVal (fmtOf dbl) (reciprocalProductOrdered dbl reciprocalFirst n w) = some out ∧
      (out-N/W).abs ≤ (if dbl then (3/1000000000000 : Rat) else 3/100000) := by
  have hwpos : 0 < W := by grind
  have hi : W⁻¹ ≤ (9 : Rat)⁻¹ := inv_anti hW (Rat.mul_pos (by decide) hwpos)
  have hq : (1/W).abs ≤ 1/9 := by
    rw [Rat.div_def, Rat.one_mul, abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hwpos))]
    simpa [Rat.div_def] using hi
  have hf : (1/W).abs ≤ maxFin (fmtOf dbl) := Rat.le_trans hq (by cases dbl <;> decide +kernel)
  obtain ⟨r, hrv, hre⟩ := fpDiv_near _ (fmtOf_ok dbl) _ _ (fpOne_val dbl) hw (by grind) hf
  let er : Rat := if dbl then 1/1000000000000000 else 1/100000000
  have her : (r-1/W).abs ≤ er := by
    apply Rat.le_trans hre
    have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have h := mul_le_mul_l hq hu0
    have hu : uR (fmtOf dbl) * (1/9) + etaR (fmtOf dbl) ≤ er := by
      cases dbl <;> decide +kernel
    exact Rat.le_trans (by grind) hu
  have hrb : r.abs ≤ 1/8 := by
    have h := abs_le_add her hq
    have he : 1/9+er ≤ (1/8 : Rat) := by cases dbl <;> decide +kernel
    grind
  have hp : (N*r).abs ≤ 163 := by
    rw [abs_mul']
    exact Rat.le_trans (mul_le_mul' hN hrb (abs_nonneg' _) (abs_nonneg' _)) (by decide +kernel)
  have hm : ∃ out, fpVal (fmtOf dbl) (reciprocalProductOrdered dbl reciprocalFirst n w) = some out ∧
      (out-N*r).abs ≤ uR (fmtOf dbl)*(N*r).abs+etaR (fmtOf dbl) := by
    cases reciprocalFirst
    · simpa [reciprocalProductOrdered] using fpMul_near _ (fmtOf_ok dbl) _ _ hn hrv
        (Rat.le_trans hp (by cases dbl <;> decide +kernel))
    · have hp' : (r*N).abs ≤ maxFin (fmtOf dbl) := by
        rw [Rat.mul_comm]; exact Rat.le_trans hp (by cases dbl <;> decide +kernel)
      simpa [reciprocalProductOrdered, Rat.mul_comm r N] using
        fpMul_near _ (fmtOf_ok dbl) _ _ hrv hn hp'
  obtain ⟨out, hout, he⟩ := hm
  let em : Rat := if dbl then 1/1000000000000 else 1/100000
  have hem : (out-N*r).abs ≤ em := by
    apply Rat.le_trans he
    have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have h := mul_le_mul_l hp hu0
    have hu : uR (fmtOf dbl)*163+etaR (fmtOf dbl) ≤ em := by cases dbl <;> decide +kernel
    exact Rat.le_trans (by grind) hu
  have hmul := reciprocal_mul_error N (1/W) r out 1297 er em hN her hem
  have heq : N/W = N*(1/W) := by simp [Rat.div_def]
  rw [← heq] at hmul
  refine ⟨out, hout, Rat.le_trans hmul ?_⟩
  cases dbl <;> decide +kernel

end StereoApprox

namespace StereoApprox
open NoCompiler.Rel.Approx NoCompiler.FP Arm64

def project64to32Ordered (reciprocalFirst : Bool) (n w : BitVec 32) : BitVec 32 :=
  let n64 := (fpConvert fpFormat32 fpFormat64 .RNE n).1
  let w64 := (fpConvert fpFormat32 fpFormat64 .RNE w).1
  (fpConvert fpFormat64 fpFormat32 .RNE (reciprocalProductOrdered true reciprocalFirst n64 w64)).1

def project64to32 (n w : BitVec 32) : BitVec 32 := project64to32Ordered true n w

/-- Precision reduction of the reciprocal-multiply sequence, including both
    input widenings and the final narrowing. This compares the actual modeled
    FP operations, rather than treating a floating-point division as exact.
    A conservative 1e-4 absolute coordinate tolerance is sufficient. -/
theorem projection_precision_bound_orders (leftReciprocalFirst rightReciprocalFirst : Bool) (n w : BitVec 32) {N W : Rat}
    (hn : fpVal fpFormat32 n = some N) (hw : fpVal fpFormat32 w = some W)
    (hN : N.abs ≤ 1296) (hW : 10 ≤ W ∧ W ≤ 2560) :
    ∃ a b, fpVal fpFormat32 (project64to32Ordered leftReciprocalFirst n w) = some a ∧
      fpVal fpFormat32 (reciprocalProductOrdered false rightReciprocalFirst n w) = some b ∧
      (a-b).abs ≤ 1/10000 := by
  have hwabs : W.abs ≤ 2560 := by
    rw [abs_of_nonneg (by grind)]; exact hW.2
  obtain ⟨N64, hn64, en⟩ := fpConvert_near fpFormat32 fpFormat64 (fmtOf_ok true) n hn
    (Rat.le_trans hN (by decide +kernel))
  obtain ⟨W64, hw64, ew⟩ := fpConvert_near fpFormat32 fpFormat64 (fmtOf_ok true) w hw
    (Rat.le_trans hwabs (by decide +kernel))
  have hu : 0 ≤ uR fpFormat64 := Rat.le_of_lt (p2_pos _)
  have en' : (N64-N).abs ≤ 1/1000000000000 := by
    apply Rat.le_trans en
    have h := mul_le_mul_l hN hu
    have h' : uR fpFormat64*1296+etaR fpFormat64 ≤ 1/1000000000000 := by decide +kernel
    exact Rat.le_trans (by grind) h'
  have ew' : (W64-W).abs ≤ 1/1000000000000 := by
    apply Rat.le_trans ew
    have h := mul_le_mul_l hwabs hu
    have h' : uR fpFormat64*2560+etaR fpFormat64 ≤ 1/1000000000000 := by decide +kernel
    exact Rat.le_trans (by grind) h'
  have hn64b : N64.abs ≤ 1297 := by have := abs_le_add en' hN; grind
  have hw64b : 9 ≤ W64 := by
    rw [abs_le_iff] at ew'
    grind
  obtain ⟨r64, hr64, er64⟩ := reciprocalProductOrdered_near true leftReciprocalFirst _ _ hn64 hw64 hn64b hw64b
  obtain ⟨r32, hr32, er32⟩ := reciprocalProductOrdered_near false rightReciprocalFirst n w hn hw (by grind) (by grind)
  have hW64pos : 0 < W64 := by grind
  have hi : W64⁻¹ ≤ (9 : Rat)⁻¹ := inv_anti hw64b (Rat.mul_pos (by decide) hW64pos)
  have hiabs : W64⁻¹.abs ≤ 1/9 := by
    rw [abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.2 hW64pos))]
    simpa [Rat.div_def] using hi
  have hnum : (N64/W64-N/W64).abs ≤ 1/1000000000000*(1/9) := by
    rw [Rat.div_def,Rat.div_def,show N64*W64⁻¹-N*W64⁻¹=(N64-N)*W64⁻¹ by grind,abs_mul']
    exact mul_le_mul' en' hiabs (abs_nonneg' _) (abs_nonneg' _)
  have hden := depth_error N W64 W 9 (1/1000000000000) (by decide) hw64b (by grind) ew'
  have hden' : (N/W64-N/W).abs ≤ 1296*(1/1000000000000)*(9*9)⁻¹ :=
    Rat.le_trans hden (mul_le_mul_r (mul_le_mul_r hN (by decide +kernel)) (by decide +kernel))
  have hratio := abs_sub_tri (N64/W64) (N/W64) (N/W)
  have hratio' : (N64/W64-N/W).abs ≤ 3/100000000000 := by
    have hc : (1/1000000000000 : Rat)*(1/9)+1296*(1/1000000000000)*(9*9)⁻¹ ≤
      3/100000000000 := by decide +kernel
    grind
  have hq : (N64/W64).abs ≤ 145 := by
    rw [Rat.div_def,abs_mul']
    exact Rat.le_trans (mul_le_mul' hn64b hiabs (abs_nonneg' _) (abs_nonneg' _)) (by decide +kernel)
  have hr64b : r64.abs ≤ 146 := by
    have h := abs_le_add er64 hq
    have hc : (145 : Rat)+3/1000000000000 ≤ 146 := by decide +kernel
    grind
  obtain ⟨a, ha, ea⟩ := fpConvert_near fpFormat64 fpFormat32 (fmtOf_ok false) _ hr64
    (Rat.le_trans hr64b (by decide +kernel))
  have ea' : (a-r64).abs ≤ 1/100000 := by
    apply Rat.le_trans ea
    have h := mul_le_mul_l hr64b (Rat.le_of_lt (p2_pos _) : 0 ≤ uR fpFormat32)
    have h' : uR fpFormat32*146+etaR fpFormat32 ≤ 1/100000 := by decide +kernel
    exact Rat.le_trans (by grind) h'
  refine ⟨a,r32,ha,hr32,?_⟩
  have t1 := abs_sub_tri a r64 r32
  have t2 := abs_sub_tri r64 (N64/W64) r32
  have t3 := abs_sub_tri (N64/W64) (N/W) r32
  have hs : (N/W-r32).abs=(r32-N/W).abs := by
    rw [show N/W-r32=-(r32-N/W) by grind,abs_neg']
  rw [hs] at t3
  have hc : (1/100000 : Rat)+3/1000000000000+3/100000000000+3/100000 ≤ 1/10000 := by decide +kernel
  grind

theorem projection_precision_bound (n w : BitVec 32) {N W : Rat}
    (hn : fpVal fpFormat32 n = some N) (hw : fpVal fpFormat32 w = some W)
    (hN : N.abs ≤ 1296) (hW : 10 ≤ W ∧ W ≤ 2560) :
    ∃ a b, fpVal fpFormat32 (project64to32 n w) = some a ∧
      fpVal fpFormat32 (reciprocalProduct false n w) = some b ∧
      (a-b).abs ≤ 1/10000 :=
  projection_precision_bound_orders true false n w hn hw hN hW

end StereoApprox
