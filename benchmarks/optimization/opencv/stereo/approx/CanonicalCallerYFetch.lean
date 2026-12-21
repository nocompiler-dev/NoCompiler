import CanonicalCallerCall
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem y_load (s : State) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.sp+104#64) 8=true) :
    execWords [0xa94627ea] s =
      ((s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+96#64))).writeReg64
        (.gpr 9) (s.mem.read64 (s.sp+104#64))).advancePC := by
  change execLdp .W64 false (.gpr 10) (.gpr 9) (.Offset .sp 96#64) s=_
  unfold execLdp
  change (if !s.spAligned then _ else _) = _
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.sp+96#64) 8 && s.mem.canRead (s.sp+96#64+8#64) 8) then _ else _) = _
  rw [show ∀ a : BitVec 64, a+96#64+8#64=a+104#64 by intro a; bv_omega,h0,h1]
  simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+96#64))).writeReg64
    (.gpr 9) (s.mem.read64 (s.sp+96#64+8#64))).advancePC = _
  rw [show ∀ a : BitVec 64, a+96#64+8#64=a+104#64 by intro a; bv_omega]

private theorem caller_y_prefix_frame (s : State) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.sp+104#64) 8=true) (j : Fin 6) :
    let t := execWords (callerYSetupWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := execWords [0x1e230380] s
  let b := ((a.writeReg64 (.gpr 10) (a.mem.read64 (a.sp+96#64))).writeReg64
        (.gpr 9) (a.mem.read64 (a.sp+104#64))).advancePC
  have L : execWords [0xa94627ea] a=b := y_load a ha h0 h1
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by omega
  rcases J with J|J|J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · exact ⟨rfl,rfl,rfl⟩
  · change (execWords [0xa94627ea] a).mem=s.mem ∧
      (execWords [0xa94627ea] a).status=s.status ∧
      (execWords [0xa94627ea] a).pc=_
    rw [L]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · change (execWords [0x9b1c2542] (execWords [0xa94627ea] a)).mem=s.mem ∧
      (execWords [0x9b1c2542] (execWords [0xa94627ea] a)).status=s.status ∧
      (execWords [0x9b1c2542] (execWords [0xa94627ea] a)).pc=_
    rw [L]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩
  · change (execWords [0x9b1c2542,0x1e220101] (execWords [0xa94627ea] a)).mem=s.mem ∧
      (execWords [0x9b1c2542,0x1e220101] (execWords [0xa94627ea] a)).status=s.status ∧
      (execWords [0x9b1c2542,0x1e220101] (execWords [0xa94627ea] a)).pc=_
    rw [L]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64=_; bv_omega⟩
  · change (execWords [0x9b1c2542,0x1e220101,0x1e280821] (execWords [0xa94627ea] a)).mem=s.mem ∧
      (execWords [0x9b1c2542,0x1e220101,0x1e280821] (execWords [0xa94627ea] a)).status=s.status ∧
      (execWords [0x9b1c2542,0x1e220101,0x1e280821] (execWords [0xa94627ea] a)).pc=_
    rw [L]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64+4#64=_; bv_omega⟩

theorem caller_y_setup_reach (s : State) (pc : s.pc=0x1028cd0)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.sp+104#64) 8=true)
    (code : ReferenceSliceCode s 0x1028cd0 callerYSetupWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerYSetupWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028cd0 _ hr code (by decide) (by decide)
  intro j
  have F := caller_y_prefix_frame s ha h0 h1 ⟨j.val,by simpa [callerYSetupWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

/-- The setup modifies only x2, x9, x10 and SIMD registers v0/v1. -/
theorem caller_y_setup_liveouts (s : State) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.sp+104#64) 8=true) :
    let t := execWords callerYSetupWords s
    t.sp=s.sp ∧ (∀ r : BitVec 5, r≠2 → r≠9 → r≠10 → t.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, r≠0 → r≠1 → t.readVReg128 r=s.readVReg128 r) := by
  let a := execWords [0x1e230380] s
  let b := ((a.writeReg64 (.gpr 10) (a.mem.read64 (a.sp+96#64))).writeReg64
    (.gpr 9) (a.mem.read64 (a.sp+104#64))).advancePC
  have L : execWords [0xa94627ea] a=b := y_load a ha h0 h1
  dsimp only
  rw [show callerYSetupWords=[0x1e230380,0xa94627ea,0x9b1c2542,0x1e220101,0x1e280821,0x1e212800] by decide,
    exec_cons,exec_cons,L]
  refine ⟨rfl,?_,?_⟩
  · intro r h2 h9 h10
    change (if r=2 then _ else if r=9 then _ else if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h2,ite_eq_right h9,ite_eq_right h10]
  · intro r h0 h1
    change (if r=0 then _ else if r=1 then _ else if r=1 then _ else if r=0 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h1,ite_eq_right h0]

#print axioms caller_y_setup_liveouts
#print axioms caller_y_setup_reach
end StereoApprox.Canonical
