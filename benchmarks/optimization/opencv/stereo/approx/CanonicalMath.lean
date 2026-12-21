import RowLanes
import NoCompiler.FP.Ops

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

/-- Finite operand admits either signed zero or a normal/subnormal number. -/
def Finite64 (a : BitVec 64) : Prop := ∃ v, fpVal fpFormat64 a = some v

/-- RNE FMA of zero with a finite operand leaves a finite nonzero accumulator
unchanged, and preserves a positive-zero accumulator even for negative inputs. -/
theorem fma_zero (a d : BitVec 64) (ha : Finite64 a) (hd : Finite64 d)
    (hz : fpIsZero fpFormat64 a = true → a = 0) : fpFma64 a 0 d = a := by
  obtain ⟨av,hav⟩ := ha
  obtain ⟨dv,hdv⟩ := hd
  unfold fpFma64 fpFma
  simp only [fpIsSignalingNaN_false _ _ hav, fpIsSignalingNaN_false _ _ hdv,
    fpIsNaN_false _ _ hav, fpIsNaN_false _ _ hdv, fpIsInf_false _ _ hav, fpIsInf_false _ _ hdv]
  have h0n : fpIsNaN fpFormat64 (0 : BitVec fpFormat64.width) = false := by decide +kernel
  have h0s : fpIsSignalingNaN fpFormat64 (0 : BitVec fpFormat64.width) = false := by decide +kernel
  have h0i : fpIsInf fpFormat64 (0 : BitVec fpFormat64.width) = false := by decide +kernel
  have h0z : fpIsZero fpFormat64 (0 : BitVec fpFormat64.width) = true := by decide +kernel
  rw [h0s,h0n,h0i,h0z]
  simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
  by_cases h : fpIsZero fpFormat64 a = true
  · rw [h]
    have ha0 := hz h
    subst a
    change BitVec.ofNat 64 (fpFormat64.packZero (if false == (false != d.msb) then false else false)) = 0
    cases he : d.msb <;> rfl
  · rw [ite_eq_right h]

/-- IEEE reciprocal multiply in the standard OpenCV order. X/Y/Z are rounded
once to FP32 before dividing (implemented as double reciprocal multiplication). -/
def standardCoordinate (numerator denominator : BitVec 64) : BitVec 32 :=
  evalFpCvt64To32 (fpMul64 (evalFp2Op64 1 0x3ff0000000000000 denominator)
    (evalFpCvt32To64 (evalFpCvt64To32 numerator)))

/-- The specialized FP64 kernel accepts already narrowed numerators. -/
def specializedCoordinate (numerator denominator : BitVec 32) : BitVec 32 :=
  StereoApprox.project64to32Ordered true numerator denominator

/-- When the canonical denominator is exactly representable in FP32, the
standard post-dot-product arithmetic agrees bit-for-bit with the specialized
reciprocal-first lane, including signed zero and infinities. -/
theorem coordinate_exact (n : BitVec 64) (w : BitVec 32) :
    standardCoordinate n (evalFpCvt32To64 w) = specializedCoordinate (evalFpCvt64To32 n) w := by
  rfl

/-- Multiplication order is immaterial for finite operands and signed zeros.
The modeled NaN propagation order is deliberately excluded here. -/
theorem mul_comm_finite (a b : BitVec 64) (ha : Finite64 a) (hb : Finite64 b) :
    fpMul64 a b = fpMul64 b a := by
  obtain ⟨av,hav⟩ := ha
  obtain ⟨bv,hbv⟩ := hb
  unfold fpMul64 fpMul
  rw [processNaNs2_none _ _ _ hav hbv, processNaNs2_none _ _ _ hbv hav]
  have hs : (a.msb != b.msb) = (b.msb != a.msb) := by cases a.msb <;> cases b.msb <;> rfl
  rw [hs]
  cases hA : fpFormat64.unpackFp a <;> cases hB : fpFormat64.unpackFp b <;> try rfl
  · simp [Nat.mul_comm, Int.add_comm]

/-- Signed 16-bit matcher disparity, widened exactly before scaling. -/
def disparity32 (d : BitVec 16) : BitVec 32 :=
  fpMul32 (evalIntToFp32_32 false (d.signExtend 32)) 0x3d800000

def specializedDenominator32 (d : BitVec 16) : BitVec 32 :=
  fpMul32 (evalIntToFp32_32 false (d.signExtend 32)) 0x3f200000

def standardDenominator64 (d : BitVec 16) : BitVec 64 :=
  fpAdd64 0 (fpFma64 0 0x4024000000000000 (evalFpCvt32To64 (disparity32 d)))

def fallbackDenominator64 (d : BitVec 16) : BitVec 64 :=
  fpMul64 (evalIntToFp64_32 false (d.signExtend 32)) 0x3fe4000000000000

/-- Exhaust all signed matcher disparity encodings, including zero, the
invalid sentinel, and negative disparities. Both conversion paths produce
the identical denominator bits; neither introduces negative zero. -/
theorem denominator_exact : ∀ i : Fin 65536,
    standardDenominator64 (BitVec.ofNat 16 i.val) =
      evalFpCvt32To64 (specializedDenominator32 (BitVec.ofNat 16 i.val)) ∧
    standardDenominator64 (BitVec.ofNat 16 i.val) = fallbackDenominator64 (BitVec.ofNat 16 i.val) := by
  native_decide

/-- Multiplication is commutative when neither input is a NaN, including
zero times infinity (which yields the default NaN in either order). -/
theorem mul_comm_order (a b : BitVec 64)
    (hab : processNaNs2 fpFormat64 a b = none) (hba : processNaNs2 fpFormat64 b a = none) :
    fpMul64 a b = fpMul64 b a := by
  unfold fpMul64 fpMul
  rw [hab,hba]
  have hs : (a.msb != b.msb) = (b.msb != a.msb) := by cases a.msb <;> cases b.msb <;> rfl
  rw [hs]
  cases hA : fpFormat64.unpackFp a <;> cases hB : fpFormat64.unpackFp b <;> try rfl
  · simp [Nat.mul_comm, Int.add_comm]

/-- The scalar fallback reverses the multiplication operands. This is still
bit equality when there is no incoming NaN, even with a zero denominator
and a zero numerator (invalid infinity-times-zero). -/
theorem fallback_coordinate_exact (n w : BitVec 64)
    (h : let r := evalFp2Op64 1 0x3ff0000000000000 w
      let a := evalFpCvt32To64 (evalFpCvt64To32 n)
      processNaNs2 fpFormat64 a r = none ∧ processNaNs2 fpFormat64 r a = none) :
    standardCoordinate n w = evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (evalFpCvt64To32 n))
      (evalFp2Op64 1 0x3ff0000000000000 w)) := by
  unfold standardCoordinate
  rw [mul_comm_order _ _ h.2 h.1]

/-- All signed matcher disparities yield a finite reciprocal or positive
infinity. This explicit finite-domain check includes the zero denominator. -/
theorem reciprocal_classification : ∀ i : Fin 65536,
    let r := evalFp2Op64 1 0x3ff0000000000000 (fallbackDenominator64 (BitVec.ofNat 16 i.val))
    (fpVal fpFormat64 r).isSome = true ∨ r = 0x7ff0000000000000 := by
  native_decide

end StereoApprox.Canonical
