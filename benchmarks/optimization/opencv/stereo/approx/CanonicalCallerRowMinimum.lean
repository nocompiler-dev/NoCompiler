import CanonicalCallerELF
import CanonicalFetched
import CanonicalCallerGuard
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem caller_row_minimum_load (s : Arm64.State)
    (hr : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true) :
    execWords [0xfc5c83a0] s=(s.writeVReg64 0 (s.mem.read64 (s.regs.read 29+(-56#64)))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 29+(-56#64)) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg64 0 (s.mem.read64 (s.regs.read 29+(-56#64)))).advancePC)=_
  simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false]

theorem caller_row_minimum_reach (s : State) (pc : s.pc=0x1028b9c)
    (hr : s.status=.Running) (code : ReferenceSliceCode s 0x1028b9c callerRowMinimumWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerRowMinimumWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028b9c _ hr code (by decide) (by decide)
  intro j
  have J : j.val=0 := by have H : j.val<1 := j.isLt; omega
  rw [J]; exact ⟨rfl,rfl,pc⟩

theorem caller_row_minimum_exact (s : State) (m : Fin 65536) (pc : s.pc=0x1028b9c)
    (hr : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true)
    (value : s.mem.read64 (s.regs.read 29+(-56#64))=signedDisparity64 (BitVec.ofNat 16 m.val)) :
    let t := execWords callerRowMinimumWords s
    t.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val) ∧
      t.regs=s.regs ∧ t.sp=s.sp ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.pc=0x1028ba0 ∧
      (∀ r : BitVec 5, r≠0 → t.readVReg128 r=s.readVReg128 r) := by
  dsimp only
  rw [show callerRowMinimumWords=[0xfc5c83a0] by decide,caller_row_minimum_load s hr]
  refine ⟨?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · change ((s.mem.read64 (s.regs.read 29+(-56#64))).zeroExtend 128).truncate 64=_
    rw [value]; simp
  · change s.pc+4#64=_
    rw [pc]; decide
  · intro r h
    change (if r=0 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h]

#print axioms caller_row_minimum_reach
#print axioms caller_row_minimum_exact
end StereoApprox.Canonical
