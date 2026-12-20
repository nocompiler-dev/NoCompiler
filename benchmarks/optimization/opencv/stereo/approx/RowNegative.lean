import RowLanes

namespace StereoApprox.Row
open Arm64 NoCompiler.FP
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A finite in-range input whose reference and optimized results differ by
one binary32 ULP. A tolerance of 10^-9 is false for this input. -/
theorem mixed_precision_tight_counterexample :
    Numerator 0x447a0000 ∧ Denominator 0x41300000 ∧
    StereoApprox.project64to32Ordered false 0x447a0000 0x41300000 = 0x42b5d174 ∧
    StereoApprox.reciprocalProductOrdered false false 0x447a0000 0x41300000 = 0x42b5d175 ∧
    ¬ (∃ x y, fpVal fpFormat32 0x42b5d174 = some x ∧ fpVal fpFormat32 0x42b5d175 = some y ∧
      (x-y).abs ≤ 1/1000000000) := by
  refine ⟨⟨1000, by native_decide, by native_decide⟩, ⟨11, by native_decide, by native_decide, by native_decide⟩, by native_decide, by native_decide, ?_⟩
  rintro ⟨x,y,hx,hy,h⟩
  have hx' : fpVal fpFormat32 0x42b5d174 = some (11915636/131072) := by native_decide
  have hy' : fpVal fpFormat32 0x42b5d175 = some (11915637/131072) := by native_decide
  rw [hx'] at hx
  rw [hy'] at hy
  cases hx; cases hy
  exact (by native_decide : ¬ ((11915636/131072 : Rat)-(11915637/131072)).abs ≤ 1/1000000000) h

#print axioms mixed_precision_tight_counterexample

end StereoApprox.Row
