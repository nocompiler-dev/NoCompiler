import CanonicalCallerELF
import CanonicalAxis
import RowBody

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem caller_x_center_exact : ∀ width : Fin 2593,
    evalFixedToFp32_32 true 1 (BitVec.ofNat 32 width.val)=center32 width.val := by native_decide

theorem caller_x_center (s : Arm64.State) (width : Fin 2593)
    (h : (s.regs.read 20).truncate 32=BitVec.ofNat 32 width.val) :
    (execWords callerXAxisCenterWords s).readVReg32 0=center32 width.val := by
  change ((evalFixedToFp32_32 true 1 ((s.regs.read 20).truncate 32)).zeroExtend 128).truncate 32=_
  rw [h]
  simpa using caller_x_center_exact width

theorem caller_x_scalar_arithmetic (s : Arm64.State) (width : Fin 2593) (x : Fin 2592)
    (hx : (s.regs.read 8).truncate 32=BitVec.ofNat 32 x.val)
    (hc : s.readVReg32 0=center32 width.val) :
    (execWords (callerXScalarWords.take 2) s).readVReg32 1=axis32 width.val x.val := by
  change ((fpSub32 ((evalIntToFp32_32 true ((s.regs.read 8).truncate 32)).zeroExtend 128 |>.truncate 32)
    (s.readVReg32 0)).zeroExtend 128).truncate 32=_
  rw [hx,hc]
  simp [axis32]

#print axioms caller_x_center
#print axioms caller_x_scalar_arithmetic
end StereoApprox.Canonical
