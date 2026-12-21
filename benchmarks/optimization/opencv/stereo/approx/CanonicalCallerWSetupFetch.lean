import CanonicalCallerWDispatch
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem w_scalar_setup_load (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 112#64)=true)
    (h0 : s.mem.canRead (s.readReg64 .sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.readReg64 .sp+120#64) 8=true) :
    execWords [0xa94733eb] s =
      ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.readReg64 .sp+112#64))).writeReg64
        (.gpr 12) (s.mem.read64 (s.readReg64 .sp+120#64))).advancePC := by
  change execLdp .W64 false (.gpr 11) (.gpr 12) (.Offset .sp 112#64) s = _
  unfold execLdp
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.readReg64 .sp+112#64) 8 &&
      s.mem.canRead (s.readReg64 .sp+112#64+8#64) 8) then _ else _) = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega,h0,h1]
  simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.readReg64 .sp+112#64))).writeReg64
    (.gpr 12) (s.mem.read64 (s.readReg64 .sp+112#64+8#64))).advancePC = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega]

private theorem scalar_setup_rest_frame (s : State) (j : Fin 9) :
    let t := execWords ((callerScalarSetupWords.drop 1).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 := by omega
  rcases J with h|h|h|h|h|h|h|h|h
  all_goals dsimp only; rw [h]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; bv_omega
  · change s.pc+4#64=_; bv_omega
  · change s.pc+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_; bv_omega

private theorem w_scalar_setup_reach_cut (s a : State) (ae : a=execWords [0xa94733eb] s) (pc : s.pc=0x1028c78)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true)
    (c0 : ReferenceSliceCode s 0x1028c78 [0xa94733eb])
    (c1 : ReferenceSliceCode s 0x1028c7c (callerScalarSetupWords.drop 1)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerScalarSetupWords s) s := by
  have L := w_scalar_setup_load s ha h0 h1
  have am : a.mem=s.mem := by rw [ae,L]; rfl
  have ar : a.status=s.status := by rw [ae,L]; rfl
  have ap : a.pc=0x1028c7c := by
    have E : a.pc=s.pc+4#64 := congrArg State.pc (ae.trans L)
    rw [E,pc]; decide
  have A : FetchTrace [0xa94733eb] s := by
    apply reference_slice_fetch s 0x1028c78 _ hr c0 (by decide) (by decide)
    intro j
    have J : j.val=0 := by have H : j.val<1 := j.isLt; omega
    rw [J]; exact ⟨rfl,rfl,pc⟩
  have B : FetchTrace (callerScalarSetupWords.drop 1) a := by
    apply reference_slice_fetch a 0x1028c7c _ (ar.trans hr)
      (reference_slice_mem s a _ _ am c1) (by decide) (by decide)
    intro j
    have F := scalar_setup_rest_frame a ⟨j.val,by simpa [callerScalarSetupWords] using j.isLt⟩
    exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) ap)⟩
  apply Core.Reach.trans (fetched_trace _ s A)
  intro t ht
  rw [← ae] at ht
  subst t
  have E : execWords callerScalarSetupWords s = execWords (callerScalarSetupWords.drop 1) a :=
    (congrArg (fun ws => execWords ws s) (show callerScalarSetupWords=[0xa94733eb]++callerScalarSetupWords.drop 1 by decide)).trans
      ((exec_append [0xa94733eb] (callerScalarSetupWords.drop 1) s).trans
        (congrArg (execWords (callerScalarSetupWords.drop 1)) ae.symm))
  rw [E]
  exact fetched_trace _ a B

theorem w_scalar_setup_reach (s : State) (pc : s.pc=0x1028c78)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true)
    (c0 : ReferenceSliceCode s 0x1028c78 [0xa94733eb])
    (c1 : ReferenceSliceCode s 0x1028c7c (callerScalarSetupWords.drop 1)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerScalarSetupWords s) s := w_scalar_setup_reach_cut s (execWords [0xa94733eb] s) rfl pc hr ha h0 h1 c0 c1

private theorem vector_geometry_prefix (s : State) (j : Fin 3) :
    let t := execWords (([0x9b1c296b,0x927d6d2a,0x9100216b] : List (BitVec 32)).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases J with h|h|h
  all_goals dsimp only; rw [h]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=s.pc+0#64; bv_omega
  · rfl
  · change s.pc+4#64+4#64=_; bv_omega

private theorem w_vector_setup_prefix_reach_cut (s a : State) (ae : a=execWords [0xa9472beb] s) (pc : s.pc=0x1028bc0)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true)
    (c0 : ReferenceSliceCode s 0x1028bc0 [0xa9472beb])
    (c1 : ReferenceSliceCode s 0x1028bc4 [0x9b1c296b,0x927d6d2a,0x9100216b]) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords (callerWVectorSetupWords.take 4) s) s := by
  have L := w_vector_setup_load s ha h0 h1
  have am : a.mem=s.mem := by rw [ae,L]; rfl
  have ar : a.status=s.status := by rw [ae,L]; rfl
  have ap : a.pc=0x1028bc4 := by
    have E : a.pc=s.pc+4#64 := congrArg State.pc (ae.trans L)
    rw [E,pc]; decide
  have A : FetchTrace [0xa9472beb] s := by
    apply reference_slice_fetch s 0x1028bc0 _ hr c0 (by decide) (by decide)
    intro j
    have J : j.val=0 := by have H : j.val<1 := j.isLt; omega
    rw [J]; exact ⟨rfl,rfl,pc⟩
  have B : FetchTrace [0x9b1c296b,0x927d6d2a,0x9100216b] a := by
    apply reference_slice_fetch a 0x1028bc4 _ (ar.trans hr)
      (reference_slice_mem s a _ _ am c1) (by decide) (by decide)
    intro j
    have F := vector_geometry_prefix a ⟨j.val,by simpa using j.isLt⟩
    exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) ap)⟩
  apply Core.Reach.trans (fetched_trace _ s A)
  intro t ht
  rw [← ae] at ht
  subst t
  have E : execWords (callerWVectorSetupWords.take 4) s = execWords [0x9b1c296b,0x927d6d2a,0x9100216b] a :=
    (congrArg (fun ws => execWords ws s) (show callerWVectorSetupWords.take 4=[0xa9472beb]++[0x9b1c296b,0x927d6d2a,0x9100216b] by decide)).trans
      ((exec_append [0xa9472beb] [0x9b1c296b,0x927d6d2a,0x9100216b] s).trans
        (congrArg (execWords [0x9b1c296b,0x927d6d2a,0x9100216b]) ae.symm))
  rw [E]
  exact fetched_trace _ a B

theorem w_vector_setup_prefix_reach (s : State) (pc : s.pc=0x1028bc0)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true)
    (c0 : ReferenceSliceCode s 0x1028bc0 [0xa9472beb])
    (c1 : ReferenceSliceCode s 0x1028bc4 [0x9b1c296b,0x927d6d2a,0x9100216b]) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords (callerWVectorSetupWords.take 4) s) s := w_vector_setup_prefix_reach_cut s (execWords [0xa9472beb] s) rfl pc hr ha h0 h1 c0 c1

private theorem vector_setup_suffix_prefix_cut (s a b : State)
    (ae : a=execWords [0x4e080401] s)
    (be : b=(a.writeReg64 (.gpr 12) (a.mem.read64 (a.sp+72#64))).advancePC) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+72#64) 8=true) (j : Fin 4) :
    let t := execWords ((callerWVectorSetupWords.drop 4).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have aa : a.spAligned=true := by rw [ae]; exact ha
  have ah : a.mem.canRead (a.sp+72#64) 8=true := by rw [ae]; exact h0
  have L : execWords [0xf94027ec] a=b := (w_vector_setup_output a aa ah).trans be.symm
  have am : a.mem=s.mem := by rw [ae]; rfl
  have ar : a.status=s.status := by rw [ae]; rfl
  have ap : a.pc=s.pc+4#64 := by rw [ae]; rfl
  have bm : b.mem=s.mem := (congrArg State.mem be).trans am
  have br : b.status=s.status := (congrArg State.status be).trans ar
  have bp : b.pc=s.pc+4#64+4#64 := by rw [be]; change a.pc+4#64=_; rw [ap]
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with h|h|h|h
  all_goals dsimp only; rw [h]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · exact ⟨rfl,rfl,rfl⟩
  · have E : execWords ((callerWVectorSetupWords.drop 4).take 2) s=execWords [0xf94027ec] a := by rw [ae]; rfl
    rw [E,L]
    exact ⟨bm,br,bp.trans (by bv_omega)⟩
  · have E : execWords ((callerWVectorSetupWords.drop 4).take 3) s=execWords [0xaa0a03ed] (execWords [0xf94027ec] a) := by rw [ae]; rfl
    rw [E,L,w_vector_setup_copy_count]
    exact ⟨bm,br,by change b.pc+4#64=_; rw [bp]; bv_omega⟩

private theorem vector_setup_suffix_prefix (s : State) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+72#64) 8=true) (j : Fin 4) :
    let t := execWords ((callerWVectorSetupWords.drop 4).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := execWords [0x4e080401] s
  let b := (a.writeReg64 (.gpr 12) (a.mem.read64 (a.sp+72#64))).advancePC
  exact vector_setup_suffix_prefix_cut s a b rfl rfl ha h0 j

theorem w_vector_setup_suffix_reach (s : State) (pc : s.pc=0x1028bd0)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+72#64) 8=true)
    (code : ReferenceSliceCode s 0x1028bd0 (callerWVectorSetupWords.drop 4)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords (callerWVectorSetupWords.drop 4) s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028bd0 _ hr code (by decide) (by decide)
  intro j
  have F := vector_setup_suffix_prefix s ha h0 ⟨j.val,by simpa [callerWVectorSetupWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

#print axioms w_scalar_setup_reach
#print axioms w_vector_setup_prefix_reach
#print axioms w_vector_setup_suffix_reach

end StereoApprox.Canonical
