import CanonicalTransition
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def ReferenceSliceCode (s : State) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ j : Fin words.length, s.mem.read32 (base+BitVec.ofNat 64 (4*j.val))=words[j.val] ∧
    s.mem.canExec (base+BitVec.ofNat 64 (4*j.val)) 4=true

theorem reference_slice_fetch (s : State) (base : BitVec 64) (words : List (BitVec 32))
    (hr : s.status=.Running) (code : ReferenceSliceCode s base words)
    (decodeWords : ∀ j : Fin words.length, (Arm64.decode words[j.val]).isSome=true)
    (aligned : ∀ j : Fin words.length, (base+BitVec.ofNat 64 (4*j.val)).toNat%4=0)
    (frames : ∀ j : Fin words.length,
      let t := execWords (words.take j.val) s
      t.mem=s.mem ∧ t.status=s.status ∧ t.pc=base+BitVec.ofNat 64 (4*j.val)) :
    FetchTrace words s := by
  apply fetch_trace_of_prefixes
  intro j
  have F := frames j
  have H := decodeWords j
  refine ⟨?_,F.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode words[j.val] with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · rw [F.2.2]; exact aligned j
  · rw [F.1,F.2.2]; exact (code j).2
  · rw [F.1,F.2.2]; exact (code j).1

theorem reference_slice_mem (s t : State) (base : BitVec 64) (ws : List (BitVec 32))
    (hm : t.mem=s.mem) (code : ReferenceSliceCode s base ws) : ReferenceSliceCode t base ws := by
  intro j
  rw [hm]
  exact code j

theorem reference_short_fetch (s : State) (pc : s.pc=0x1581a8)
    (hr : s.status=.Running) (code : ReferenceSliceCode s 0x1581a8 standardScalarEntryWords) :
    FetchTrace standardScalarEntryWords s := by
  apply reference_slice_fetch s 0x1581a8 standardScalarEntryWords hr code (by decide) (by decide)
  intro j
  have H : j.val<6 := by simpa [standardScalarEntryWords] using j.isLt
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by omega
  rcases J with J|J|J|J|J|J
  all_goals rw [J]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; rw [pc] <;> decide
  · change s.pc+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64+4#64+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64+4#64+4#64+4#64=_; rw [pc] <;> decide

theorem reference_scalar_tail_fetch (s : State) (pc : s.pc=0x1581ac)
    (hr : s.status=.Running) (code : ReferenceSliceCode s 0x1581ac (standardScalarEntryWords.drop 1)) :
    FetchTrace (standardScalarEntryWords.drop 1) s := by
  apply reference_slice_fetch s 0x1581ac _ hr code (by decide) (by decide)
  intro j
  have H : j.val<5 := by simpa [standardScalarEntryWords] using j.isLt
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
  rcases J with J|J|J|J|J
  all_goals rw [J]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; rw [pc] <;> decide
  · change s.pc+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64+4#64=_; rw [pc] <;> decide
  · change s.pc+4#64+4#64+4#64+4#64=_; rw [pc] <;> decide

theorem reference_vector_exit_fetch (s : State) (pc : s.pc=0x158460)
    (hr : s.status=.Running) (code : ReferenceSliceCode s 0x158460 (standardVectorExitWords.take 4))
    (ha : s.spAligned=true) (hp : s.mem.canRead (s.sp+96#64) 8=true) :
    FetchTrace (standardVectorExitWords.take 4) s := by
  apply reference_slice_fetch s 0x158460 _ hr code (by decide) (by decide)
  intro j
  have F := vector_exit_fetch_prefix_frame s ha hp ⟨j.val,by simpa [standardVectorExitWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

private theorem reference_jump_frame (q : State) :
    (execWords [0x17ffff4f] q).status=q.status ∧ (execWords [0x17ffff4f] q).mem=q.mem := by
  have E : execWords [0x17ffff4f] q=q.setPC (q.pc+(-708#64)) := rfl
  have S (p : BitVec 64) : (q.setPC p).status=q.status := rfl
  have M (p : BitVec 64) : (q.setPC p).mem=q.mem := rfl
  exact ⟨(congrArg State.status E).trans (S (q.pc+(-708#64))),(congrArg State.mem E).trans (M (q.pc+(-708#64)))⟩

/-- Actual reference vector exit, including the jump into the scalar setup
only for a nonempty remainder. -/
theorem reference_vector_transition_reach (s : State) (pc : s.pc=0x158460)
    (hr : s.status=.Running) (ha : s.spAligned=true) (hp : s.mem.canRead (s.sp+96#64) 8=true)
    (code : ReferenceSliceCode s 0x158460 (standardVectorExitWords.take 4))
    (jump : ReferenceSliceCode s 0x158470 [0x17ffff4f])
    (tail : ReferenceSliceCode s 0x1581ac (standardScalarEntryWords.drop 1)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=if s.mem.read64 (s.sp+96#64)=s.regs.read 28 then
        execWords (standardVectorExitWords.take 4) s
        else execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) s) s := by
  let a := execWords (standardVectorExitWords.take 4) s
  have A := vector_exit_prefix s ha hp
  have AR := vector_exit_status s ha hp
  have R := fetched_trace (standardVectorExitWords.take 4) s (reference_vector_exit_fetch s pc hr code ha hp)
  apply Core.Reach.trans R
  intro u hu
  change u=a at hu
  subst u
  by_cases h : s.mem.read64 (s.sp+96#64)=s.regs.read 28
  · exact .done (by rw [ite_eq_left h])
  · have P : a.pc=0x158470 := by rw [A.2.2.2,ite_eq_right h,pc]; decide
    let b := execWords [0x17ffff4f] a
    have J := reference_slice_mem s a _ _ A.2.2.1 jump ⟨0,by decide⟩
    have Step := fetched_word a 0x17ffff4f (.b (-708#64)) (by decide) (AR.trans hr)
      (by rw [P]; decide) (by rw [P]; exact J.2) (by rw [P]; exact J.1)
    have BP : b.pc=0x1581ac := by change a.pc+(-708#64)=_; rw [P]; decide
    have BR : b.status=a.status := (reference_jump_frame a).1
    have BM : b.mem=s.mem := (reference_jump_frame a).2.trans A.2.2.1
    have T := fetched_trace (standardScalarEntryWords.drop 1) b
      (reference_scalar_tail_fetch b BP (BR.trans (AR.trans hr)) (reference_slice_mem s b _ _ BM tail))
    rw [ite_eq_right h]
    have E : execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) s=
        execWords (standardScalarEntryWords.drop 1) b := by unfold b a; rw [← exec_append,← exec_append]; rfl
    rw [E]
    apply Core.Reach.trans (show Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=b) a from
      .step trivial ⟨b,Step.1⟩ (fun t ht => .done (Step.2 t ht)))
    intro t ht
    subst t
    exact T

#print axioms reference_vector_transition_reach
end StereoApprox.Canonical
