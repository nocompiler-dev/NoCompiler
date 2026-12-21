import CanonicalCallerWVectorLoop
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def WVectorCode (s : State) : Prop :=
  ReferenceSliceCode s 0x1028be0 callerVectorGuardWords

def WVectorCodeSeparated (s : State) (n : Nat) : Prop :=
  ∀ k<n, ∀ j : Fin 36, ∀ i<4, 32≤
    (0x1028be0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (wVectorOut s+BitVec.ofNat 64 (32*k))).toNat

private theorem w_vector_slice (s : State) (H : WVectorCode s)
    (off len : Nat) (bound : off+len≤36) :
    ReferenceSliceCode s (0x1028be0#64+BitVec.ofNat 64 (4*off))
      ((callerVectorGuardWords.drop off).take len) := by
  intro j
  have J : j.val<len := by have := j.isLt; simp only [List.length_take] at this; omega
  let k : Fin 36 := ⟨off+j.val,by omega⟩
  have E : 0x1028be0#64+BitVec.ofNat 64 (4*off)+BitVec.ofNat 64 (4*j.val)=
      0x1028be0#64+BitVec.ofNat 64 (4*k.val) := by
    change _=0x1028be0#64+BitVec.ofNat 64 (4*(off+j.val))
    rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]
  have W : ((callerVectorGuardWords.drop off).take len)[j.val]=callerVectorGuardWords[k.val]'(by simp [callerVectorGuardWords]) := by
    rw [List.getElem_take,List.getElem_drop]
  rw [E,W]
  exact H ⟨k.val,by simpa [callerVectorGuardWords] using k.isLt⟩

private theorem w_advance_prefix (s : State) (j : Fin 4) :
    let t := execWords (wVectorAdvanceWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=s.pc+0#64; bv_omega
  · rfl
  · change s.pc+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64=_; bv_omega

private theorem w_vector_iteration_reach_cut (s a b c : State)
    (ha : a=execWords [0x6d7f8d62] s)
    (hb : b=execWords wArithmeticWords a)
    (hc : c=execWords [0xad3f8d82] b) (pc : s.pc=0x1028be0)
    (hr : s.status=.Running) (code : WVectorCode s)
    (sep : WVectorCodeSeparated s 1)
    (r0 : s.mem.canRead (wVectorIn s) 8=true)
    (r1 : s.mem.canRead (s.regs.read 11) 8=true)
    (w0 : s.mem.canWrite (wVectorOut s) 16=true)
    (w1 : s.mem.canWrite (s.regs.read 12) 16=true) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=wVectorStep s) s := by
  have A := w_vector_load_frame s r0 r1
  rw [← ha] at A
  have ap : a.pc=0x1028be4 := by rw [A.2.2.2.1,pc]; decide
  have B := w_arithmetic_full_frame a
  rw [← hb] at B
  have bm : b.mem=s.mem := B.1.trans A.1
  have br : b.regs=s.regs := B.2.1.trans A.2.1
  have bs : b.status=s.status := B.2.2.1.trans A.2.2.1
  have bp : b.pc=0x1028c5c := by
    rw [hb,w_arithmetic_pc a _ (fun _ h => h),ap]
    decide
  have bw0 : b.mem.canWrite (wVectorOut b) 16=true := by unfold wVectorOut; rw [bm,br]; exact w0
  have bw1 : b.mem.canWrite (b.regs.read 12) 16=true := by rw [bm,br]; exact w1
  have C := w_vector_store_frame b bw0 bw1
  rw [← hc] at C
  have cp : c.pc=0x1028c60 := by rw [C.2.2.1,bp]; decide
  have cs : c.status=s.status := C.2.1.trans bs
  have CF : ∀ p, 32≤(p-wVectorOut s).toNat → c.mem.read8 p=s.mem.read8 p := by
    intro p hp
    have base : wVectorOut b=wVectorOut s := by unfold wVectorOut; rw [br]
    have H := w_vector_store_other b bw0 bw1 p (by rw [base]; exact hp)
    rw [← hc] at H
    exact H.trans (congrArg (fun m : Memory => m.read8 p) bm)
  have CM : Typed.MemMono s.mem c.mem := by
    have E : c.mem=(b.mem.write128 (b.regs.read 12-16#64) (b.readVReg128 2)).write128
        (b.regs.read 12) (b.readVReg128 3) := congrArg State.mem (hc.trans (w_vector_store b bw0 bw1))
    have mono128 (m : Memory) (p : BitVec 64) (v : BitVec 128) :
        Typed.MemMono m (m.write128 p v) := by
      unfold Memory.write128
      exact Typed.MemMono.trans (Typed.memMono_writeSized m .X64 p (v.extractLsb' 0 64))
        (Typed.memMono_writeSized _ .X64 _ _)
    have H := Typed.MemMono.trans (mono128 b.mem (b.regs.read 12-16#64) (b.readVReg128 2))
      (mono128 (b.mem.write128 (b.regs.read 12-16#64) (b.readVReg128 2)) (b.regs.read 12) (b.readVReg128 3))
    rw [← bm,E]; exact H
  have CC : WVectorCode c := by
    intro j
    let k : Fin 36 := ⟨j.val,by simpa [callerVectorGuardWords] using j.isLt⟩
    let p := 0x1028be0#64+BitVec.ofNat 64 (4*j.val)
    have D := read32_preserved c.mem s.mem p (fun i hi => CF _ (by
      have H := sep 0 (by decide) k i hi
      simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using H))
    exact ⟨D.trans (code j).1,(Adequacy.canExec_congr (m:=s.mem) (m':=c.mem) CM.1 p 4).trans (code j).2⟩
  have L : FetchTrace [0x6d7f8d62] s := by
    apply reference_slice_fetch s 0x1028be0 _ hr (w_vector_slice s code 0 1 (by decide)) (by decide) (by decide)
    intro j
    have J : j.val=0 := by have := j.isLt; simp at this; omega
    rw [J]
    exact ⟨rfl,rfl,pc⟩
  have AR : FetchTrace wArithmeticWords a := by
    apply reference_slice_fetch a 0x1028be4 _ (A.2.2.1.trans hr)
      (reference_slice_mem s a _ _ A.1 (w_vector_slice s code 1 30 (by decide))) (by decide) (by decide)
    intro j
    have F := w_arithmetic_frame a (wArithmeticWords.take j.val) (fun w h => List.mem_of_mem_take h)
    have P := w_arithmetic_pc a (wArithmeticWords.take j.val) (fun w h => List.mem_of_mem_take h)
    have len : (wArithmeticWords.take j.val).length=j.val := List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt j.isLt))
    rw [len,ap] at P
    exact ⟨F.1,F.2.2.1,P⟩
  have ST : FetchTrace [0xad3f8d82] b := by
    apply reference_slice_fetch b 0x1028c5c _ (bs.trans hr)
      (reference_slice_mem s b _ _ bm (w_vector_slice s code 31 1 (by decide))) (by decide) (by decide)
    intro j
    have J : j.val=0 := by have := j.isLt; simp at this; omega
    rw [J]
    exact ⟨rfl,rfl,bp⟩
  have ADV : FetchTrace wVectorAdvanceWords c := by
    apply reference_slice_fetch c 0x1028c60 _ (cs.trans hr) (w_vector_slice c CC 32 4 (by decide)) (by decide) (by decide)
    intro j
    have F := w_advance_prefix c ⟨j.val,by simpa [wVectorAdvanceWords,callerVectorGuardWords] using j.isLt⟩
    exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) cp)⟩
  have E : wVectorStep s=execWords wVectorAdvanceWords c := by
    rw [hc,hb,ha]
    unfold wVectorStep
    rw [← exec_append,← exec_append,← exec_append]
    rfl
  apply Core.Reach.trans (fetched_trace _ s L)
  intro t ht
  rw [← ha] at ht
  subst t
  apply Core.Reach.trans (fetched_trace _ a AR)
  intro t ht
  rw [← hb] at ht
  subst t
  apply Core.Reach.trans (fetched_trace _ b ST)
  intro t ht
  rw [← hc] at ht
  subst t
  rw [E]
  exact fetched_trace _ c ADV

theorem w_vector_iteration_reach (s : State) (pc : s.pc=0x1028be0)
    (hr : s.status=.Running) (code : WVectorCode s)
    (sep : WVectorCodeSeparated s 1)
    (r0 : s.mem.canRead (wVectorIn s) 8=true)
    (r1 : s.mem.canRead (s.regs.read 11) 8=true)
    (w0 : s.mem.canWrite (wVectorOut s) 16=true)
    (w1 : s.mem.canWrite (s.regs.read 12) 16=true) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=wVectorStep s) s := by
  let a := execWords [0x6d7f8d62] s
  let b := execWords wArithmeticWords a
  let c := execWords [0xad3f8d82] b
  exact w_vector_iteration_reach_cut s a b c rfl rfl rfl pc hr code sep r0 r1 w0 w1

private theorem w_vector_head_reach (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : State) (h : WVectorHead m src (n+1) s) (hr : s.status=.Running)
    (code : WVectorCode s) (sep : WVectorCodeSeparated s (n+1)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=wVectorStep s) s := by
  have r0 := h.reads 0 (by omega)
  have r1 := h.reads 1 (by omega)
  have w0 := h.writes 0 (by omega)
  have w1 := h.writes 1 (by omega)
  simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at r0 w0
  have E1 : wVectorIn s+BitVec.ofNat 64 (8*1)=s.regs.read 11 := by unfold wVectorIn; bv_omega
  have E2 : wVectorOut s+BitVec.ofNat 64 (16*1)=s.regs.read 12 := by unfold wVectorOut; bv_omega
  rw [E1] at r1
  rw [E2] at w1
  exact w_vector_iteration_reach s h.pc hr code (fun k hk j i hi => sep k (by omega) j i hi) r0 r1 w0 w1

theorem w_vector_loop_reach (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : State) (h : WVectorHead m src (n+1) s) (hr : s.status=.Running)
    (code : WVectorCode s) (sep : WVectorCodeSeparated s (n+1)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN wVectorStep (n+1) s) s := by
  induction n generalizing s src with
  | zero => exact w_vector_head_reach m src 0 s h hr code sep
  | succ n ih =>
    let a := wVectorStep s
    have F := w_vector_loop_step m src (n+1) s h
    obtain ⟨effect,status,pc,count,next,input,g,v,mono,sp⟩ := F
    have ac : WVectorCode a := by
      intro j
      let k : Fin 36 := ⟨j.val,by simpa [callerVectorGuardWords] using j.isLt⟩
      let p := 0x1028be0#64+BitVec.ofNat 64 (4*j.val)
      have D := read32_preserved a.mem s.mem p (fun i hi => effect.other _ (by
        have H := sep 0 (by omega) k i hi
        simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using H))
      exact ⟨D.trans (code j).1,(Adequacy.canExec_congr (m:=s.mem) (m':=a.mem) mono.1 p 4).trans (code j).2⟩
    have ase : WVectorCodeSeparated a (n+1) := by
      intro k hk j i hi
      have A : wVectorOut a=wVectorOut s+32#64 := effect.next
      rw [A]
      have B : wVectorOut s+32#64+BitVec.ofNat 64 (32*k)=wVectorOut s+BitVec.ofNat 64 (32*(k+1)) := by
        rw [Nat.mul_succ,BitVec.ofNat_add]; bv_omega
      rw [B]
      exact sep (k+1) (by omega) j i hi
    apply Core.Reach.trans (w_vector_head_reach m src (n+1) s h hr code sep)
    intro t ht
    change t=a at ht
    subst t
    exact ih (fun j => src (j+8)) a (next (by omega)) (status.trans hr) ac ase

#print axioms w_vector_iteration_reach
#print axioms w_vector_loop_reach
end StereoApprox.Canonical
