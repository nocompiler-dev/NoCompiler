import CanonicalCallerWVectorSetup
import CanonicalCallerWSetup
import CanonicalCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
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

end StereoApprox.Canonical
