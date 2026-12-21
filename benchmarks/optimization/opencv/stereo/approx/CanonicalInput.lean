import CanonicalDot
import CanonicalAxis

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP NoCompiler.Rel.Approx
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Unsigned pixel and row index conversion for the measured standard loop. -/
def index64 (i : Nat) : BitVec 64 := evalIntToFp64_32 true (BitVec.ofNat 32 i)

private theorem index_facts : ∀ i : Fin 2592,
    fpVal fpFormat64 (index64 i.val) = some i.val ∧
    fpFma64 0 0x3ff0000000000000 (index64 i.val) = index64 i.val ∧
    (fpIsZero fpFormat64 (index64 i.val) = true → index64 i.val = 0) := by
  native_decide

/-- Canonical homogeneous coordinates reduce to the actual specialized
caller inputs, including the pre-division FP32 narrowing of X/Y/Z. -/
theorem canonical_dot_inputs (width height : Fin 2593) (x y : Fin 2592) (d : Fin 65536)
    (hx : x.val < width.val) (hy : y.val < height.val) :
    let X := index64 x.val
    let Y := index64 y.val
    let D := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
    evalFpCvt64To32 (dot X Y D 0x3ff0000000000000 0 0 (center64 width.val) 0) = axis32 width.val x.val ∧
    evalFpCvt64To32 (dot X Y D 0 0x3ff0000000000000 0 (center64 height.val) 0) = axis32 height.val y.val ∧
    evalFpCvt64To32 (dot X Y D 0 0 0 0x408f400000000000 0) = 0x447a0000 ∧
    dot X Y D 0 0 0x4024000000000000 0 0 = evalFpCvt32To64 (specializedDenominator32 (BitVec.ofNat 16 d.val)) := by
  dsimp only
  have X := index_facts x
  have Y := index_facts y
  have D := disparity_grid d
  have fx : Finite64 (index64 x.val) := ⟨x.val,X.1⟩
  have fy : Finite64 (index64 y.val) := ⟨y.val,Y.1⟩
  have fd : Finite64 (evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))) := ⟨_,D⟩
  rw [dot_x _ _ _ _ fx fy fd X.2.1 X.2.2, dot_y _ _ _ _ fx fy fd Y.2.1 Y.2.2,
    dot_z _ _ _ fx fy fd, dot_w _ _ _ fx fy]
  exact ⟨axis_exact width x hx, axis_exact height y hy, by decide +kernel, (denominator_exact d).1⟩

end StereoApprox.Canonical
