import CanonicalCallerWVectorSetup
import CanonicalCallerWSetup
import CanonicalCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel NoCompiler.ISA.AArch64.Typed StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

structure WScalarSetupInput (m : Fin 65536) (src : Nat → Fin 65536)
    (n : Nat) (entry : BitVec 64) (s : Arm64.State) : Prop where
  pc : s.pc=entry
  align : checkAddrSPAligned s (.Offset .sp 112#64)=true
  stack0 : s.mem.canRead (s.sp+112#64) 8=true
  stack1 : s.mem.canRead (s.sp+120#64) 8=true
  count : s.regs.read 9-s.regs.read 10=BitVec.ofNat 64 n
  minimum : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  scale : s.readVReg32 9=0x3f200000
  range : (s.regs.read 20).truncate 32=4081#32
  placeholder : s.readVReg32 10=0x41200000
  reads : ∀ j<n, s.mem.canRead (wSetupSource s+(s.regs.read 10 <<< 1)+BitVec.ofNat 64 (2*j)) 2=true
  values : ∀ j<n, s.mem.read16 (wSetupSource s+(s.regs.read 10 <<< 1)+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val
  writes : ∀ j<n, s.mem.canWrite (s.regs.read 23+(s.regs.read 10 <<< 2)+BitVec.ofNat 64 (4*j)) 4=true
  separate : ∀ j<n, ∀ k<n, ∀ i<2,
    4≤(wSetupSource s+(s.regs.read 10 <<< 1)+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (s.regs.read 23+(s.regs.read 10 <<< 2)+BitVec.ofNat 64 (4*k))).toNat

theorem w_scalar_setup_exact (m : Fin 65536) (src : Nat → Fin 65536)
    (n : Nat) (s : Arm64.State) (h : WScalarSetupInput m src n 0x1028c78 s) :
    let t := execWords callerScalarSetupWords s
    WLoopHead m src n t ∧ t.mem=s.mem ∧ t.status=s.status ∧
    wBase t=s.regs.read 23+(s.regs.read 10 <<< 2) := by
  have R := caller_w_setup s h.pc h.align h.stack0 h.stack1
  let t := execWords callerScalarSetupWords s
  have A : t.regs.read 11=wSetupSource s+(s.regs.read 10 <<< 1) := R.1
  have B : t.regs.read 12=s.regs.read 23+(s.regs.read 10 <<< 2) := R.2.1
  have M : t.mem=s.mem := R.2.2.2.1
  refine ⟨⟨R.2.2.2.2.2.2.2,R.2.2.1.trans h.count,?_,?_,?_,?_,?_,?_,?_,?_⟩,M,R.2.2.2.2.1,B⟩
  · change (t.readVReg128 0).truncate 64=_
    rw [R.2.2.2.2.2.2.1 0]
    exact h.minimum
  · change (t.readVReg128 9).truncate 32=_
    rw [R.2.2.2.2.2.2.1 9]
    exact h.scale
  · rw [R.2.2.2.2.2.1 20 (by decide) (by decide) (by decide)]
    exact h.range
  · change (t.readVReg128 10).truncate 32=_
    rw [R.2.2.2.2.2.2.1 10]
    exact h.placeholder
  · intro j hj; rw [M,A]; exact h.reads j hj
  · intro j hj
    rw [M,A]
    change (s.mem.read16 _).signExtend 64=_
    rw [h.values j hj]
  · intro j hj; rw [M,B]; exact h.writes j hj
  · intro j hj k hk i hi; rw [A,B]; exact h.separate j hj k hk i hi

#print axioms w_scalar_setup_exact

def wTailEntry (s : Arm64.State) :=
  execWords callerScalarSetupWords (execWords callerVectorTailWords s)

private theorem w_tail_entry_cut (s a t : Arm64.State)
    (ha : a=execWords callerVectorTailWords s)
    (ht : t=execWords callerScalarSetupWords a)
    (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (h : WScalarSetupInput m src n 0x1028c70 s)
    (nonempty : s.regs.read 10≠s.regs.read 9) :
    WLoopHead m src n t ∧ t.mem=s.mem ∧ t.status=s.status ∧
    wBase t=s.regs.read 23+(s.regs.read 10 <<< 2) := by
  have A : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧
      a.pc=0x1028c78 ∧ a.sp=s.sp := by
    have R : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧
      a.pc=(if s.regs.read 10=s.regs.read 9 then 0x1028cd0 else 0x1028c78) ∧ a.sp=s.sp := by
      rw [ha]; exact w_vector_tail_dispatch s h.pc
    rw [ite_eq_right nonempty] at R
    exact R
  have S : wSetupSource a=wSetupSource s := by unfold wSetupSource; rw [A.2.1,A.2.2.2.2.2,A.1]
  have H : WScalarSetupInput m src n 0x1028c78 a := by
    refine ⟨A.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change a.spAligned=true
      unfold State.spAligned
      rw [A.2.2.2.2.2]
      exact h.align
    · rw [A.2.1,A.2.2.2.2.2]; exact h.stack0
    · rw [A.2.1,A.2.2.2.2.2]; exact h.stack1
    · rw [A.1]; exact h.count
    · change (a.readVReg128 0).truncate 64=_
      rw [A.2.2.2.1 0]; exact h.minimum
    · change (a.readVReg128 9).truncate 32=_
      rw [A.2.2.2.1 9]; exact h.scale
    · rw [A.1]; exact h.range
    · change (a.readVReg128 10).truncate 32=_
      rw [A.2.2.2.1 10]; exact h.placeholder
    · intro j hj; rw [A.2.1,S,A.1]; exact h.reads j hj
    · intro j hj; rw [A.2.1,S,A.1]; exact h.values j hj
    · intro j hj; rw [A.2.1,A.1]; exact h.writes j hj
    · intro j hj k hk i hi; rw [S,A.1]; exact h.separate j hj k hk i hi
  rw [ht]
  have R := w_scalar_setup_exact m src n a H
  exact ⟨R.1,R.2.1.trans A.2.1,R.2.2.1.trans A.2.2.1,by rw [R.2.2.2,A.1]⟩

theorem w_tail_entry (s : Arm64.State)
    (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (h : WScalarSetupInput m src n 0x1028c70 s) (nonempty : s.regs.read 10≠s.regs.read 9) :
    WLoopHead m src n (wTailEntry s) ∧ (wTailEntry s).mem=s.mem ∧
    (wTailEntry s).status=s.status ∧ wBase (wTailEntry s)=s.regs.read 23+(s.regs.read 10 <<< 2) :=
  w_tail_entry_cut s (execWords callerVectorTailWords s) (wTailEntry s) rfl rfl m src n h nonempty

#print axioms w_tail_entry

private theorem read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, b.read8 (p+BitVec.ofNat 64 i)=a.read8 (p+BitVec.ofNat 64 i)) :
    b.read64 p=a.read64 p := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view8,← readLE_view8]
  apply Machine.readLE_congr
  exact h

private theorem read16_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<2, b.read8 (p+BitVec.ofNat 64 i)=a.read8 (p+BitVec.ofNat 64 i)) :
    b.read16 p=a.read16 p := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view2,← readLE_view2]
  apply Machine.readLE_congr
  exact h

structure WTailSeparation (g n : Nat) (s : Arm64.State) : Prop where
  stack : ∀ off : Nat, off=112 ∨ off=120 → ∀ i<8,
    32*g≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-wVectorOut s).toNat
  source : ∀ j<n, ∀ i<2,
    32*g≤(wSetupSource s+(s.regs.read 10 <<< 1)+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-wVectorOut s).toNat

private theorem w_tail_transfer_cut (s t : Arm64.State) (m : Fin 65536) (src : Nat → Fin 65536)
    (g n : Nat) (h : WScalarSetupInput m src n 0x1028be0 s)
    (sep : WTailSeparation g n s) (pc : t.pc=0x1028c70)
    (frame : ∀ p, 32*g≤(p-wVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p)
    (regs : ∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → t.regs.read r=s.regs.read r)
    (simd : ∀ r : BitVec 5, r=0 ∨ r=9 ∨ r=10 → t.readVReg128 r=s.readVReg128 r)
    (mono : MemMono s.mem t.mem) (sp : t.sp=s.sp) :
    WScalarSetupInput m src n 0x1028c70 t := by
  have Stack0 : t.mem.read64 (t.sp+112#64)=s.mem.read64 (s.sp+112#64) := by
    rw [sp]
    apply read64_frame
    intro i hi
    exact frame _ (sep.stack 112 (by decide) i hi)
  have Stack1 : t.mem.read64 (t.sp+120#64)=s.mem.read64 (s.sp+120#64) := by
    rw [sp]
    apply read64_frame
    intro i hi
    exact frame _ (sep.stack 120 (by decide) i hi)
  have S : wSetupSource t=wSetupSource s := by
    unfold wSetupSource
    rw [Stack0,Stack1,regs 28 (by decide) (by decide) (by decide)]
  have R10 := regs 10 (by decide) (by decide) (by decide)
  have R23 := regs 23 (by decide) (by decide) (by decide)
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change t.spAligned=true; unfold State.spAligned; rw [sp]; exact h.align
  · rw [sp]; exact w_mono_read mono _ _ h.stack0
  · rw [sp]; exact w_mono_read mono _ _ h.stack1
  · rw [regs 9 (by decide) (by decide) (by decide),R10]; exact h.count
  · change (t.readVReg128 0).truncate 64=_
    rw [simd 0 (by decide)]; exact h.minimum
  · change (t.readVReg128 9).truncate 32=_
    rw [simd 9 (by decide)]; exact h.scale
  · rw [regs 20 (by decide) (by decide) (by decide)]; exact h.range
  · change (t.readVReg128 10).truncate 32=_
    rw [simd 10 (by decide)]; exact h.placeholder
  · intro j hj; rw [S,R10]; exact w_mono_read mono _ _ (h.reads j hj)
  · intro j hj
    rw [S,R10]
    have E : t.mem.read16 (wSetupSource s+(s.regs.read 10 <<< 1)+BitVec.ofNat 64 (2*j))=
        s.mem.read16 (wSetupSource s+(s.regs.read 10 <<< 1)+BitVec.ofNat 64 (2*j)) := by
      apply read16_frame
      intro i hi
      exact frame _ (sep.source j hj i hi)
    rw [E,h.values j hj]
  · intro j hj; rw [R23,R10,w_mono_write mono]; exact h.writes j hj
  · intro j hj k hk i hi; rw [S,R10,R23]; exact h.separate j hj k hk i hi

theorem w_tail_transfer (s : Arm64.State) (m : Fin 65536) (src : Nat → Fin 65536)
    (g n : Nat) (h : WVectorHead m src (g+1) s)
    (tail : WScalarSetupInput m (fun j => src (8*(g+1)+j)) n 0x1028be0 s)
    (sep : WTailSeparation (g+1) n s) :
    WScalarSetupInput m (fun j => src (8*(g+1)+j)) n 0x1028c70 (runN wVectorStep (g+1) s) := by
  have V := w_vector_loop_exact m src g s h
  apply w_tail_transfer_cut s _ m _ (g+1) n tail sep V.2.1
  · intro p hp; exact V.1.other p (by omega)
  · exact V.2.2.2.2.2.1
  · intro r hr
    apply V.2.2.2.2.2.2.1
    rcases hr with rfl|rfl|rfl <;> decide
  · exact V.2.2.2.2.2.2.2.1
  · exact V.2.2.2.2.2.2.2.2

#print axioms w_tail_transfer

private theorem w_phase_join_cut (s b : Arm64.State) (m : Fin 65536) (src : Nat → Fin 65536)
    (g n : Nat)
    (V : ExactPhase wVectorOut 8 (g+1)
      (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s b)
    (H : WScalarSetupInput m (fun j => src (8*(g+1)+j)) (n+1) 0x1028c70 b)
    (size : 4*(8*(g+1)+(n+1))<2^64)
    (base : b.regs.read 23+(b.regs.read 10 <<< 2)=wVectorOut s+BitVec.ofNat 64 (32*(g+1)))
    (status : b.status=s.status) :
    let t := runN wStep (n+1) (wTailEntry b)
    (∀ j<8*(g+1)+(n+1), t.mem.read32 (wVectorOut s+BitVec.ofNat 64 (4*j))=
      fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) ∧
    (∀ p, 4*(8*(g+1)+(n+1))≤(p-wVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028cd0 ∧ t.status=s.status := by
  have nonempty : b.regs.read 10≠b.regs.read 9 := by
    intro e
    have C := H.count
    rw [e,BitVec.sub_self] at C
    have N := congrArg BitVec.toNat C
    simp [Nat.mod_eq_of_lt (show n+1<2^64 by omega)] at N
  have T := w_tail_entry b m (fun j => src (8*(g+1)+j)) (n+1) H nonempty
  have S := w_loop_exact m (fun j => src (8*(g+1)+j)) n (wTailEntry b) T.1 (by omega)
  have J := exact_phase_join wVectorOut wBase 8 1 (g+1) (n+1)
    (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s b (wTailEntry b) _
    V S.1 T.2.1 (T.2.2.2.trans base) (by omega)
  refine ⟨?_,?_,S.2.1,S.2.2.2.trans (T.2.2.1.trans status)⟩
  · intro j hj; exact J.1 j (by omega)
  · intro p hp; exact J.2 p (by omega)

theorem w_vector_scalar_exact (s : Arm64.State) (m : Fin 65536) (src : Nat → Fin 65536)
    (g n : Nat) (h : WVectorHead m src (g+1) s)
    (tail : WScalarSetupInput m (fun j => src (8*(g+1)+j)) (n+1) 0x1028be0 s)
    (sep : WTailSeparation (g+1) (n+1) s)
    (size : 4*(8*(g+1)+(n+1))<2^64)
    (base : s.regs.read 23+(s.regs.read 10 <<< 2)=wVectorOut s+BitVec.ofNat 64 (32*(g+1))) :
    let b := runN wVectorStep (g+1) s
    let t := runN wStep (n+1) (wTailEntry b)
    (∀ j<8*(g+1)+(n+1), t.mem.read32 (wVectorOut s+BitVec.ofNat 64 (4*j))=
      fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) ∧
    (∀ p, 4*(8*(g+1)+(n+1))≤(p-wVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028cd0 ∧ t.status=s.status := by
  have V := w_vector_loop_exact m src g s h
  have T := w_tail_transfer s m src g (n+1) h tail sep
  have B : (runN wVectorStep (g+1) s).regs.read 23+((runN wVectorStep (g+1) s).regs.read 10 <<< 2)=
      wVectorOut s+BitVec.ofNat 64 (32*(g+1)) := by
    rw [V.2.2.2.2.2.1 23 (by decide) (by decide) (by decide),V.2.2.2.2.2.1 10 (by decide) (by decide) (by decide)]
    exact base
  exact w_phase_join_cut s _ m src g n V.1 T size B V.2.2.2.1

#print axioms w_vector_scalar_exact

private theorem w_vector_only_cut (s b : Arm64.State) (m : Fin 65536) (src : Nat → Fin 65536)
    (g : Nat) (V : ExactPhase wVectorOut 8 (g+1)
      (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s b)
    (pc : b.pc=0x1028c70) (equal : b.regs.read 10=b.regs.read 9)
    (status : b.status=s.status) :
    let t := execWords callerVectorTailWords b
    (∀ j<8*(g+1), t.mem.read32 (wVectorOut s+BitVec.ofNat 64 (4*j))=
      fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) ∧
    (∀ p, 32*(g+1)≤(p-wVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028cd0 ∧ t.status=s.status := by
  have A := w_vector_tail_dispatch b pc
  rw [show callerVectorTailWords=[0xeb09015f,0x540002e0] by decide]
  dsimp only at A
  rw [ite_eq_left equal] at A
  refine ⟨?_,?_,A.2.2.2.2.1,A.2.2.1.trans status⟩
  · intro j hj; rw [A.2.1]; exact V.outputs j hj
  · intro p hp; rw [A.2.1]; exact V.other p (by omega)

theorem w_vector_only_exact (s : Arm64.State) (m : Fin 65536) (src : Nat → Fin 65536)
    (g : Nat) (h : WVectorHead m src (g+1) s)
    (equal : s.regs.read 10=s.regs.read 9) :
    let t := execWords callerVectorTailWords (runN wVectorStep (g+1) s)
    (∀ j<8*(g+1), t.mem.read32 (wVectorOut s+BitVec.ofNat 64 (4*j))=
      fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) ∧
    (∀ p, 32*(g+1)≤(p-wVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028cd0 ∧ t.status=s.status := by
  have V := w_vector_loop_exact m src g s h
  have E : (runN wVectorStep (g+1) s).regs.read 10=(runN wVectorStep (g+1) s).regs.read 9 := by
    rw [V.2.2.2.2.2.1 10 (by decide) (by decide) (by decide),V.2.2.2.2.2.1 9 (by decide) (by decide) (by decide)]
    exact equal
  exact w_vector_only_cut s _ m src g V.1 V.2.1 E V.2.2.2.1

#print axioms w_vector_only_exact

end StereoApprox.Canonical
