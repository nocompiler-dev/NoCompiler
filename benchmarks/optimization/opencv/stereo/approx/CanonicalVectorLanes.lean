import CanonicalScalar
import RowLanes

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row

private theorem lane64_gen (f : Nat → BitVec 64) (i : Nat) (hi : i < 2) :
    lane64 (genSimdLanes true 64 fun j => (f j).zeroExtend 128) i = f i := by
  unfold lane64
  rw [getSimdLane_trunc64 (by decide), laneN_gen (by decide), ite_eq_left (show i < (if true then 128 else 64)/64 from hi), ofNat_zext64]

/-- Reference vector dot products use FMLA by element, with the coordinate
vector as the first multiplicand and the Q coefficient in lane zero. -/
theorem fmla64_elem_lane (a x coefficient : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdFpElem true true 0#2 0#2 a x coefficient).1 i =
      evalFp3Op64 false false (lane64 x i) (lane64 coefficient 0) (lane64 a i) := by
  change lane64 (genSimdLanes true 64 fun j => (evalFp3Op64 false false (lane64 x j) (lane64 coefficient 0) (lane64 a j)).zeroExtend 128) i = _
  exact lane64_gen _ i hi

theorem add64_lane (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdFpThreeSame true false 1#2 26#5 0 a b).1 i = evalFp2Op64 2 (lane64 a i) (lane64 b i) := by
  change lane64 (genSimdLanes true 64 fun j => (evalFp2Op64 2 (lane64 a j) (lane64 b j)).zeroExtend 128) i = _
  exact lane64_gen _ i hi

/-- Dot product with the exact multiplicand ordering of the measured vector
loop, as opposed to the scalar FMADD operand order. -/
def vectorDotLane (x y d a b c e : BitVec 64) : BitVec 64 :=
  evalFp2Op64 2 e (evalFp3Op64 false false d c (evalFp3Op64 false false y b
    (evalFp3Op64 false false x a 0)))

def vectorDot (x y d a b c e : BitVec 128) : BitVec 128 :=
  (simdFpThreeSame true false 1#2 26#5 0 e
    (simdFpElem true true 0#2 0#2
      (simdFpElem true true 0#2 0#2 (simdFpElem true true 0#2 0#2 0 x a).1 y b).1 d c).1).1

theorem vector_dot_lane (x y d a b c e : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (vectorDot x y d a b c e) i =
    vectorDotLane (lane64 x i) (lane64 y i) (lane64 d i) (lane64 a 0) (lane64 b 0) (lane64 c 0) (lane64 e i) := by
  unfold vectorDot vectorDotLane
  rw [add64_lane _ _ i hi, fmla64_elem_lane _ _ _ i hi, fmla64_elem_lane _ _ _ i hi, fmla64_elem_lane _ _ _ i hi]
  have h : lane64 0 i = 0 := by
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> decide
  rw [h]

/-- The scalar and vector FMADD order agree on finite operands. -/
theorem fma_comm_finite (a x y : BitVec 64) (ha : Finite64 a) (hx : Finite64 x) (hy : Finite64 y) :
    fpFma64 a x y = fpFma64 a y x := by
  obtain ⟨av,hav⟩ := ha
  obtain ⟨xv,hxv⟩ := hx
  obtain ⟨yv,hyv⟩ := hy
  unfold fpFma64 fpFma
  simp only [fpIsSignalingNaN_false _ _ hav,fpIsSignalingNaN_false _ _ hxv,fpIsSignalingNaN_false _ _ hyv,
    fpIsNaN_false _ _ hav,fpIsNaN_false _ _ hxv,fpIsNaN_false _ _ hyv,
    fpIsInf_false _ _ hav,fpIsInf_false _ _ hxv,fpIsInf_false _ _ hyv,
    Bool.false_and,Bool.and_false,Bool.false_or,Bool.false_eq_true,ite_false]
  have hs : (@BitVec.msb fpFormat64.width x != @BitVec.msb fpFormat64.width y) =
      (@BitVec.msb fpFormat64.width y != @BitVec.msb fpFormat64.width x) := by
    cases @BitVec.msb fpFormat64.width x <;> cases @BitVec.msb fpFormat64.width y <;> rfl
  rw [hs, Bool.or_comm (fpIsZero fpFormat64 x) (fpIsZero fpFormat64 y)]
  by_cases hxy : (fpIsZero fpFormat64 y || fpIsZero fpFormat64 x) = true
  · rw [ite_eq_left hxy,ite_eq_left hxy]
  · rw [ite_eq_right hxy,ite_eq_right hxy]
    by_cases hz : fpIsZero fpFormat64 a = true
    · rw [ite_eq_left hz,ite_eq_left hz]
      exact mul_comm_finite x y ⟨xv,hxv⟩ ⟨yv,hyv⟩
    · rw [ite_eq_right hz,ite_eq_right hz]
      simp [Nat.mul_comm,Int.add_comm]
      rfl

private theorem finite_zero : Finite64 0 := ⟨0,by decide +kernel⟩
private theorem finite_one : Finite64 0x3ff0000000000000 := ⟨1,by decide +kernel⟩
private theorem finite_ten : Finite64 0x4024000000000000 := ⟨10,by decide +kernel⟩

private theorem fma_zero_right (a d : BitVec 64) (ha : Finite64 a) (hd : Finite64 d)
    (hz : fpIsZero fpFormat64 a = true → a = 0) : fpFma64 a d 0 = a := by
  rw [fma_comm_finite a d 0 ha hd finite_zero, fma_zero a d ha hd hz]

/-- Canonical vector dot products simplify to the same scalar Q expressions.
The accumulator at a zero term is positive zero or the finite pixel index. -/
theorem vector_dot_x (x y d e : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d)
    (hu : fpFma64 0 0x3ff0000000000000 x = x)
    (hz : fpIsZero fpFormat64 x = true → x = 0) :
    vectorDotLane x y d 0x3ff0000000000000 0 0 e = fpAdd64 e x := by
  change fpAdd64 e (fpFma64 (fpFma64 (fpFma64 0 x 0x3ff0000000000000) y 0) d 0) = _
  rw [fma_comm_finite 0 x _ finite_zero hx finite_one,hu,fma_zero_right _ _ hx hy hz,fma_zero_right _ _ hx hd hz]

theorem vector_dot_y (x y d e : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d)
    (hu : fpFma64 0 0x3ff0000000000000 y = y)
    (hz : fpIsZero fpFormat64 y = true → y = 0) :
    vectorDotLane x y d 0 0x3ff0000000000000 0 e = fpAdd64 e y := by
  change fpAdd64 e (fpFma64 (fpFma64 (fpFma64 0 x 0) y 0x3ff0000000000000) d 0) = _
  rw [fma_zero_right _ _ finite_zero hx (fun _ => rfl), fma_comm_finite 0 y _ finite_zero hy finite_one,hu,
    fma_zero_right _ _ hy hd hz]

theorem vector_dot_z (x y d : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d) :
    vectorDotLane x y d 0 0 0 0x408f400000000000 = 0x408f400000000000 := by
  change fpAdd64 0x408f400000000000 (fpFma64 (fpFma64 (fpFma64 0 x 0) y 0) d 0) = _
  rw [fma_zero_right _ _ finite_zero hx (fun _ => rfl),fma_zero_right _ _ finite_zero hy (fun _ => rfl),
    fma_zero_right _ _ finite_zero hd (fun _ => rfl)]
  decide +kernel

theorem vector_dot_w (x y d : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d) :
    vectorDotLane x y d 0 0 0x4024000000000000 0 = fpAdd64 0 (fpFma64 0 0x4024000000000000 d) := by
  change fpAdd64 0 (fpFma64 (fpFma64 (fpFma64 0 x 0) y 0) d 0x4024000000000000) = _
  rw [fma_zero_right _ _ finite_zero hx (fun _ => rfl),fma_zero_right _ _ finite_zero hy (fun _ => rfl),
    fma_comm_finite 0 d _ finite_zero hd finite_ten]

end StereoApprox.Canonical
