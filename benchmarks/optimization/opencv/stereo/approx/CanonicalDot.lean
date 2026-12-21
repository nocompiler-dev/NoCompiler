import CanonicalScalar
import CanonicalMinimum

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem finite_zero : Finite64 0 := ⟨0, by decide +kernel⟩

private theorem zero_positive : fpIsZero fpFormat64 (0#64) = true → (0#64) = 0 := fun _ => rfl

/-- The two scalar Q rows with only one nonzero coordinate coefficient. -/
theorem dot_x (x y d c : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d)
    (hu : fpFma64 0 0x3ff0000000000000 x = x)
    (hz : fpIsZero fpFormat64 x = true → x = 0) :
    dot x y d 0x3ff0000000000000 0 0 c 0 = fpAdd64 c x := by
  change fpAdd64 c (fpFma64 (fpFma64 (fpFma64 0 0x3ff0000000000000 x) 0 y) 0 d) = _
  rw [hu,fma_zero _ _ hx hy hz,fma_zero _ _ hx hd hz]

theorem dot_y (x y d c : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d)
    (hu : fpFma64 0 0x3ff0000000000000 y = y)
    (hz : fpIsZero fpFormat64 y = true → y = 0) :
    dot x y d 0 0x3ff0000000000000 0 c 0 = fpAdd64 c y := by
  change fpAdd64 c (fpFma64 (fpFma64 (fpFma64 0 0 x) 0x3ff0000000000000 y) 0 d) = _
  rw [fma_zero _ _ finite_zero hx zero_positive, hu, fma_zero _ _ hy hd hz]

theorem dot_z (x y d : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) (hd : Finite64 d) :
    dot x y d 0 0 0 0x408f400000000000 0 = 0x408f400000000000 := by
  change fpAdd64 0x408f400000000000 (fpFma64 (fpFma64 (fpFma64 0 0 x) 0 y) 0 d) = _
  rw [fma_zero _ _ finite_zero hx zero_positive, fma_zero _ _ finite_zero hy zero_positive,
    fma_zero _ _ finite_zero hd zero_positive]
  decide +kernel

theorem dot_w (x y d : BitVec 64) (hx : Finite64 x) (hy : Finite64 y) :
    dot x y d 0 0 0x4024000000000000 0 0 = fpAdd64 0 (fpFma64 0 0x4024000000000000 d) := by
  change fpAdd64 0 (fpFma64 (fpFma64 (fpFma64 0 0 x) 0 y) 0x4024000000000000 d) = _
  rw [fma_zero _ _ finite_zero hx zero_positive,fma_zero _ _ finite_zero hy zero_positive]

end StereoApprox.Canonical
