import NoCompiler.ISA.AArch64.Rel.SoundVecFp
import ProjectionBounds

/-! Lane identities for the actual floating-point operations in the measured
projection row. These use the AArch64 evaluator's vector conversion, division,
multiplication and by-element multiplication functions. -/
namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel NoCompiler.FP

def lane32 (v : BitVec 128) (i : Nat) : BitVec 32 := (getSimdLane v 32 i).truncate 32
def lane64 (v : BitVec 128) (i : Nat) : BitVec 64 := (getSimdLane v 64 i).truncate 64

private theorem lane32_gen (q : Bool) (f : Nat → BitVec 32) (i : Nat)
    (hi : i < (if q then 128 else 64) / 32) :
    lane32 (genSimdLanes q 32 fun j => (f j).zeroExtend 128) i = f i := by
  unfold lane32
  rw [getSimdLane_trunc32, laneN_gen (by decide), ite_eq_left hi, ofNat_zext32]
  simp

private theorem lane64_gen (f : Nat → BitVec 64) (i : Nat) (hi : i < 2) :
    lane64 (genSimdLanes true 64 fun j => (f j).zeroExtend 128) i = f i := by
  unfold lane64
  rw [getSimdLane_trunc64 (by decide), laneN_gen (by decide), ite_eq_left (show i < (if true then 128 else 64)/64 from hi), ofNat_zext64]

/-- FCVTL and FCVTL2 select the lower or upper pair of source lanes. -/
theorem widen_lane (q : Bool) (v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdFpCvt64 q false 0 v).1 i = evalFpCvt32To64 (lane32 v ((if q then 2 else 0)+i)) := by
  change lane64 (genSimdLanes true 64 fun j => (evalFpCvt32To64 (lane32 v ((if q then 2 else 0)+j))).zeroExtend 128) i = _
  exact lane64_gen _ i hi

/-- FCVTN writes the lower two lanes and clears the high half. -/
theorem narrow_lane (v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane32 (simdFpCvt64 false true 0 v).1 i = evalFpCvt64To32 (lane64 v i) := by
  change lane32 (genSimdLanes false 32 fun j => (evalFpCvt64To32 (lane64 v j)).zeroExtend 128) i = _
  exact lane32_gen false _ i hi

/-- FCVTN2 retains the lower lanes and inserts the narrowed upper pair. -/
theorem narrow2_low (d v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane32 (simdFpCvt64 true true d v).1 i = lane32 d i := by
  unfold lane32
  rw [getSimdLane_trunc32]
  change (laneN (genSimdLanes true 32 fun j => if true && decide (j < 2) then getSimdLane d 32 j else
     (evalFpCvt64To32 (lane64 v (j-2))).zeroExtend 128) 32 i).truncate 32 = _
  have hi4 : i < 4 := by omega
  rw [laneN_gen (by decide), ite_eq_left (show i < (if true then 128 else 64)/32 from hi4)]
  simp only [Bool.true_and, decide_eq_true_eq, hi, ite_true]
  rw [getSimdLane_laneN (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]
  rw [getSimdLane_laneN (by decide)]

theorem narrow2_high (d v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane32 (simdFpCvt64 true true d v).1 (i+2) = evalFpCvt64To32 (lane64 v i) := by
  unfold lane32
  rw [getSimdLane_trunc32]
  change (laneN (genSimdLanes true 32 fun j => if true && decide (j < 2) then getSimdLane d 32 j else
     (evalFpCvt64To32 (lane64 v (j-2))).zeroExtend 128) 32 (i+2)).truncate 32 = _
  have hi4 : i+2 < 4 := by omega
  rw [laneN_gen (by decide), ite_eq_left (show i+2 < (if true then 128 else 64)/32 from hi4)]
  simp only [Bool.true_and, decide_eq_true_eq, show ¬ i+2 < 2 by omega, ite_false, Nat.add_sub_cancel, ofNat_zext32]
  simp

/-- The measured FDIV and FMUL vector encodings have the scalar IEEE lane semantics. -/
theorem div64_lane (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdFpThreeSame true true 1#2 31#5 0 a b).1 i = evalFp2Op64 1 (lane64 a i) (lane64 b i) := by
  change lane64 (genSimdLanes true 64 fun j => (evalFp2Op64 1 (lane64 a j) (lane64 b j)).zeroExtend 128) i = _
  exact lane64_gen _ i hi

theorem div32_lane (a b : BitVec 128) (i : Nat) (hi : i < 4) :
    lane32 (simdFpThreeSame true true 0#2 31#5 0 a b).1 i = evalFp2Op32 1 (lane32 a i) (lane32 b i) := by
  change lane32 (genSimdLanes true 32 fun j => (evalFp2Op32 1 (lane32 a j) (lane32 b j)).zeroExtend 128) i = _
  exact lane32_gen true _ i hi

theorem mul64_lane (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdFpThreeSame true true 1#2 27#5 0 a b).1 i = evalFp2Op64 0 (lane64 a i) (lane64 b i) := by
  change lane64 (genSimdLanes true 64 fun j => (evalFp2Op64 0 (lane64 a j) (lane64 b j)).zeroExtend 128) i = _
  exact lane64_gen _ i hi

theorem mul32_lane (a b : BitVec 128) (i : Nat) (hi : i < 4) :
    lane32 (simdFpThreeSame true true 0#2 27#5 0 a b).1 i = evalFp2Op32 0 (lane32 a i) (lane32 b i) := by
  change lane32 (genSimdLanes true 32 fun j => (evalFp2Op32 0 (lane32 a j) (lane32 b j)).zeroExtend 128) i = _
  exact lane32_gen true _ i hi

/-- FMUL by element selects lane zero for the broadcast Y and Z numerators. -/
theorem mul64_elem0 (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdFpElem true true 0#2 2#2 0 a b).1 i = evalFp2Op64 0 (lane64 a i) (lane64 b 0) := by
  change lane64 (genSimdLanes true 64 fun j => (evalFp2Op64 0 (lane64 a j) (lane64 b 0)).zeroExtend 128) i = _
  exact lane64_gen _ i hi

theorem mul32_elem0 (a b : BitVec 128) (i : Nat) (hi : i < 4) :
    lane32 (simdFpElem true false 0#2 2#2 0 a b).1 i = evalFp2Op32 0 (lane32 a i) (lane32 b 0) := by
  change lane32 (genSimdLanes true 32 fun j => (evalFp2Op32 0 (lane32 a j) (lane32 b 0)).zeroExtend 128) i = _
  exact lane32_gen true _ i hi

/-- Arithmetic dataflow of the measured four-pixel FP64 vector body. -/
def coordinates64 (x w y z : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 :=
  let one : BitVec 128 := 0x3ff00000000000003ff0000000000000
  let rlo := (simdFpThreeSame true true 1#2 31#5 0 one (simdFpCvt64 false false 0 w).1).1
  let rhi := (simdFpThreeSame true true 1#2 31#5 0 one (simdFpCvt64 true false 0 w).1).1
  let pack (lo hi : BitVec 128) := (simdFpCvt64 true true (simdFpCvt64 false true 0 lo).1 hi).1
  let xlo := (simdFpThreeSame true true 1#2 27#5 0 rlo (simdFpCvt64 false false 0 x).1).1
  let xhi := (simdFpThreeSame true true 1#2 27#5 0 rhi (simdFpCvt64 true false 0 x).1).1
  let ylo := (simdFpElem true true 0#2 2#2 0 rlo y).1
  let yhi := (simdFpElem true true 0#2 2#2 0 rhi y).1
  let zlo := (simdFpElem true true 0#2 2#2 0 rlo z).1
  let zhi := (simdFpElem true true 0#2 2#2 0 rhi z).1
  (pack xlo xhi, pack ylo yhi, pack zlo zhi)

/-- Arithmetic dataflow of the measured four-pixel FP32 vector body. -/
def coordinates32 (x w y z : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 :=
  let one : BitVec 128 := 0x3f8000003f8000003f8000003f800000
  let r := (simdFpThreeSame true true 0#2 31#5 0 one w).1
  ((simdFpThreeSame true true 0#2 27#5 0 x r).1,
    (simdFpElem true false 0#2 2#2 0 r y).1,
    (simdFpElem true false 0#2 2#2 0 r z).1)

private theorem one64_lane (i : Nat) (hi : i < 2) :
    lane64 0x3ff00000000000003ff0000000000000 i = 0x3ff0000000000000 := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> decide

private theorem one32_lane (i : Nat) (hi : i < 4) :
    lane32 0x3f8000003f8000003f8000003f800000 i = 0x3f800000 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Each output lane implements the ordered mixed-precision expression. -/
theorem coordinates64_lane (x w y z : BitVec 128) (yf zf : BitVec 32) (i : Nat) (hi : i < 4)
    (hy : lane64 y 0 = evalFpCvt32To64 yf) (hz : lane64 z 0 = evalFpCvt32To64 zf) :
    let c := coordinates64 x w y z
    lane32 c.1 i = StereoApprox.project64to32Ordered true (lane32 x i) (lane32 w i) ∧
    lane32 c.2.1 i = StereoApprox.project64to32Ordered true yf (lane32 w i) ∧
    lane32 c.2.2 i = StereoApprox.project64to32Ordered true zf (lane32 w i) := by
  by_cases h : i < 2
  · simp only [coordinates64]
    rw [narrow2_low _ _ i h, narrow2_low _ _ i h, narrow2_low _ _ i h]
    simp only [narrow_lane _ i h, mul64_lane _ _ i h, mul64_elem0 _ _ i h,
      div64_lane _ _ i h, one64_lane i h, widen_lane _ _ i h, Bool.false_eq_true, ite_false,
      Nat.zero_add, hy, hz]
    exact ⟨rfl,rfl,rfl⟩
  · let j := i-2
    have hj : j < 2 := by omega
    have he : i = j+2 := by omega
    rw [he]
    simp only [coordinates64]
    rw [narrow2_high _ _ j hj, narrow2_high _ _ j hj, narrow2_high _ _ j hj]
    simp only [mul64_lane _ _ j hj, mul64_elem0 _ _ j hj, div64_lane _ _ j hj,
      one64_lane j hj, widen_lane _ _ j hj, ite_true, Nat.add_comm (2 : Nat) j, hy, hz]
    exact ⟨rfl,rfl,rfl⟩

theorem coordinates32_lane (x w y z : BitVec 128) (i : Nat) (hi : i < 4) :
    let c := coordinates32 x w y z
    lane32 c.1 i = StereoApprox.reciprocalProductOrdered false false (lane32 x i) (lane32 w i) ∧
    lane32 c.2.1 i = StereoApprox.reciprocalProductOrdered false true (lane32 y 0) (lane32 w i) ∧
    lane32 c.2.2 i = StereoApprox.reciprocalProductOrdered false true (lane32 z 0) (lane32 w i) := by
  simp only [coordinates32, mul32_lane _ _ i hi, mul32_elem0 _ _ i hi, div32_lane _ _ i hi, one32_lane i hi]
  exact ⟨rfl,rfl,rfl⟩

/-- The input range and pointwise finite-output error contract. -/
def Numerator (x : BitVec 32) : Prop := ∃ n, fpVal fpFormat32 x = some n ∧ n.abs ≤ 1296

def Denominator (x : BitVec 32) : Prop := ∃ w, fpVal fpFormat32 x = some w ∧ 10 ≤ w ∧ w ≤ 2560

def Near (a b : BitVec 32) : Prop := ∃ x y, fpVal fpFormat32 a = some x ∧ fpVal fpFormat32 b = some y ∧ (x-y).abs ≤ 1/10000

theorem ordered_near (l r : Bool) (n w : BitVec 32) (hn : Numerator n) (hw : Denominator w) :
    Near (StereoApprox.project64to32Ordered l n w) (StereoApprox.reciprocalProductOrdered false r n w) := by
  obtain ⟨N,hN,hNb⟩ := hn
  obtain ⟨W,hW,hWb⟩ := hw
  exact StereoApprox.projection_precision_bound_orders l r n w hN hW hNb hWb

/-- The four-pixel dataflow produces twelve finite, pairwise close coordinates. -/
theorem vector_coordinates_near (x w y32 z32 y64 z64 : BitVec 128)
    (hx : ∀ i < 4, Numerator (lane32 x i)) (hw : ∀ i < 4, Denominator (lane32 w i))
    (hy : Numerator (lane32 y32 0)) (hz : Numerator (lane32 z32 0))
    (hy64 : lane64 y64 0 = evalFpCvt32To64 (lane32 y32 0))
    (hz64 : lane64 z64 0 = evalFpCvt32To64 (lane32 z32 0)) :
    ∀ i < 4, let a := coordinates64 x w y64 z64; let b := coordinates32 x w y32 z32
      Near (lane32 a.1 i) (lane32 b.1 i) ∧ Near (lane32 a.2.1 i) (lane32 b.2.1 i) ∧
      Near (lane32 a.2.2 i) (lane32 b.2.2 i) := by
  intro i hi
  have l := coordinates64_lane x w y64 z64 _ _ i hi hy64 hz64
  have r := coordinates32_lane x w y32 z32 i hi
  dsimp only at l r ⊢
  rw [l.1, l.2.1, l.2.2, r.1, r.2.1, r.2.2]
  exact ⟨ordered_near true false _ _ (hx i hi) (hw i hi),
    ordered_near true true _ _ hy (hw i hi), ordered_near true true _ _ hz (hw i hi)⟩

end StereoApprox.Row
