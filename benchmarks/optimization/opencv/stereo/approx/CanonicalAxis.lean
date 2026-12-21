import CanonicalMath

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- OpenCV's canonical Q translation is -width/2 in binary64. -/
def center64 (width : Nat) : BitVec 64 :=
  fpNeg fpFormat64 (fpMul64 (evalIntToFp64_32 true (BitVec.ofNat 32 width)) 0x3fe0000000000000)

def center32 (width : Nat) : BitVec 32 :=
  fpMul32 (evalIntToFp32_32 true (BitVec.ofNat 32 width)) 0x3f000000

/-- The fast caller's x calculation (also used for y). -/
def axis32 (width pixel : Nat) : BitVec 32 :=
  fpSub32 (evalIntToFp32_32 true (BitVec.ofNat 32 pixel)) (center32 width)

def axis64 (width pixel : Nat) : BitVec 64 :=
  fpAdd64 (center64 width) (evalIntToFp64_32 true (BitVec.ofNat 32 pixel))

/-- Exhaust the benchmark's width/pixel domain, subsuming its smaller height
limit. This includes equality of the signed-zero encoding at the center. -/
theorem axis_exact : ∀ w : Fin 2593, ∀ x : Fin 2592,
    x.val < w.val → evalFpCvt64To32 (axis64 w.val x.val) = axis32 w.val x.val := by
  native_decide

end StereoApprox.Canonical
