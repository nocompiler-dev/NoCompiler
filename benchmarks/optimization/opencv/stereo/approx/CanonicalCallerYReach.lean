import CanonicalCallerYCompose
import CanonicalCallerModeFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Fetch the complete measured Y setup and mode selection from one entry. -/
theorem caller_y_mode_reach (s : State) (height : Fin 2593) (row : Fin 2592)
    (pc : s.pc=0x1028cd0) (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.sp+104#64) 8=true)
    (w0 : s.mem.canWrite (s.sp+88#64) 8=true)
    (w1 : s.mem.canWrite (s.sp+128#64) 16=true)
    (hy : (s.regs.read 28).truncate 32=BitVec.ofNat 32 row.val)
    (hh : (s.regs.read 8).truncate 32= -BitVec.ofNat 32 height.val)
    (hc : s.readVReg32 8=0x3f000000#32)
    (yc : ReferenceSliceCode s 0x1028cd0 callerYSetupWords)
    (mc : ReferenceSliceCode s 0x1028ce8 callerModeWords)
    (sep : CallerModeCodeSeparated s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=callerYModeEntry s) s := by
  let a := execWords callerYSetupWords s
  have Y := caller_y_setup s height row pc ha h0 h1 hy hh hc
  obtain ⟨_,_,am,ar,ap⟩ := Y
  have L := caller_y_setup_liveouts s ha h0 h1
  have asp : a.sp=s.sp := L.1
  have aa : a.spAligned=true := by unfold State.spAligned; rw [asp]; exact ha
  have aw0 : a.mem.canWrite (a.sp+88#64) 8=true := by rw [am,asp]; exact w0
  have aw1 : a.mem.canWrite (a.sp+128#64) 16=true := by rw [am,asp]; exact w1
  have ac : ReferenceSliceCode a 0x1028ce8 callerModeWords := reference_slice_mem s a _ _ am mc
  have ase : CallerModeCodeSeparated a := by
    intro j i hi
    change 8≤(_-(a.sp+88#64)).toNat ∧ 16≤(_-(a.sp+128#64)).toNat
    rw [asp]
    exact sep j i hi
  apply Core.Reach.trans (caller_y_setup_reach s pc hr ha h0 h1 yc)
  intro t ht
  change t=a at ht
  subst t
  exact caller_mode_reach a ap (ar.trans hr) aa aw0 aw1 ac ase

#print axioms caller_y_mode_reach
end StereoApprox.Canonical
