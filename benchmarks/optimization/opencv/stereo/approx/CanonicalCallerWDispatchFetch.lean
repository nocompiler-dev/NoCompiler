import CanonicalCallerWDispatch
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem w_dispatch_reach (s : State) (pc : s.pc=0x1028ba0)
    (hr : s.status=.Running)
    (code : ReferenceSliceCode s 0x1028ba0 callerWDispatchWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerWDispatchWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028ba0 _ hr code (by decide) (by decide)
  intro j
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
    have H : j.val<3 := by simpa [callerWDispatchWords] using j.isLt
    omega
  rcases J with h|h|h
  all_goals rw [h]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; rw [pc] <;> decide
  · change s.pc+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64=_; rw [pc] <;> decide

#print axioms w_dispatch_reach


theorem w_small_reach (s : State) (pc : s.pc=0x1028bac)
    (hr : s.status=.Running)
    (code : ReferenceSliceCode s 0x1028bac callerWSmallWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerWSmallWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028bac _ hr code (by decide) (by decide)
  intro j
  have J : j.val=0 ∨ j.val=1 := by
    have H : j.val<2 := by simpa [callerWSmallWords] using j.isLt
    omega
  rcases J with h|h
  all_goals rw [h]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; rw [pc] <;> decide
  · change s.pc+4#64=_; rw [pc] <;> decide

#print axioms w_small_reach


theorem w_tail_reach (s : State) (pc : s.pc=0x1028c70)
    (hr : s.status=.Running)
    (code : ReferenceSliceCode s 0x1028c70 callerVectorTailWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerVectorTailWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028c70 _ hr code (by decide) (by decide)
  intro j
  have J : j.val=0 ∨ j.val=1 := by
    have H : j.val<2 := by simpa [callerVectorTailWords] using j.isLt
    omega
  rcases J with h|h
  all_goals rw [h]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; rw [pc] <;> decide
  · change s.pc+4#64=_; rw [pc] <;> decide

#print axioms w_tail_reach

end StereoApprox.Canonical
