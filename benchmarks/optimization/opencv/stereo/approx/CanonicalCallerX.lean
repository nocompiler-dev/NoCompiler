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
def xOut (s : Arm64.State) := s.regs.read 19+(s.regs.read 8 <<< 2)

private theorem caller_x_store (s : Arm64.State)
    (hp : s.mem.canWrite (xOut s) 4=true) :
    execWords [0xbc287a61] s=(s.setMem (s.mem.write32 (xOut s) (s.readVReg32 1))).advancePC := by
  change (if !(s.mem.canWrite (xOut s) 4) then _ else _) = _
  rw [hp]
  rfl

theorem caller_x_scalar_stored (s : Arm64.State) (width : Fin 2593) (x : Fin 2592)
    (hx : (s.regs.read 8).truncate 32=BitVec.ofNat 32 x.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hp : s.mem.canWrite (xOut s) 4=true) :
    let t := execWords (callerXScalarWords.take 3) s
    t.mem=s.mem.write32 (xOut s) (axis32 width.val x.val) ∧
    t.status=s.status ∧ t.pc=s.pc+12#64 ∧
    t.regs=s.regs ∧ t.readVReg32 0=s.readVReg32 0 := by
  let a := execWords (callerXScalarWords.take 2) s
  have V := caller_x_scalar_arithmetic s width x hx hc
  have M : a.mem=s.mem := rfl
  have O : xOut a=xOut s := rfl
  have P : a.mem.canWrite (xOut a) 4=true := by rw [M,O]; exact hp
  have E : execWords (callerXScalarWords.take 3) s=execWords [0xbc287a61] a := by
    unfold a
    rw [show callerXScalarWords.take 3=(callerXScalarWords.take 2)++[0xbc287a61] by decide]
    unfold execWords
    rw [List.foldl_append]
  dsimp only
  rw [E,caller_x_store a P]
  refine ⟨?_,rfl,?_,rfl,rfl⟩
  · change a.mem.write32 (xOut a) (a.readVReg32 1)=_
    rw [M,O,V]
  · change s.pc+4#64+4#64+4#64=_
    bv_omega

#print axioms caller_x_scalar_stored

end StereoApprox.Canonical
