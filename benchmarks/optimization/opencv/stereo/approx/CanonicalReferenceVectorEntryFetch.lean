import CanonicalReferenceVectorSetup
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The vector setup scratch interval must exclude every fetched byte. -/
def ReferenceScratchCodeSeparated (s : State) (base : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∀ j : Fin ws.length, ∀ i<4, 48≤
    (base+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-(s.sp+144#64)).toNat

theorem reference_scratch_code_transport (s t : State) (base : BitVec 64) (ws : List (BitVec 32))
    (code : ReferenceSliceCode s base ws) (sep : ReferenceScratchCodeSeparated s base ws)
    (M : Typed.MemMono s.mem t.mem)
    (F : ∀ p, 48≤(p-(s.sp+144#64)).toNat → t.mem.read8 p=s.mem.read8 p) :
    ReferenceSliceCode t base ws := by
  intro j
  let p := base+BitVec.ofNat 64 (4*j.val)
  have R := read32_preserved t.mem s.mem p (fun i hi => F (p+BitVec.ofNat 64 i) (sep j i hi))
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) M.1 p 4
  exact ⟨R.trans (code j).1,X.trans (code j).2⟩

theorem reference_vector_entry_fetch (s : State) (src : Nat → Fin 65536) (g : Nat)
    (h : ReferenceVectorEntryMemory s src g) (pc : s.pc=0x15835c)
    (hr : s.status=.Running) (code : ReferenceSliceCode s 0x15835c standardVectorEntryWords)
    (sep : ReferenceScratchCodeSeparated s 0x15835c standardVectorEntryWords) :
    FetchTrace standardVectorEntryWords s := by
  let a := s.setMem (referenceVectorPairStack s)
  let b := s.setMem (referenceVectorStack s)
  have AC := reference_scratch_code_transport s a 0x15835c standardVectorEntryWords code sep
    (reference_vector_pair_stack_mono s) (reference_vector_pair_stack_other s)
  have BC := reference_scratch_code_transport s b 0x15835c standardVectorEntryWords code sep
    (reference_vector_stack_mono s) (reference_vector_stack_other s)
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 12 := ⟨j.val,by simpa [standardVectorEntryWords] using j.isLt⟩
  let t := execWords (standardVectorEntryWords.take j.val) s
  have F := reference_vector_entry_prefix_frame s h.stackAligned (h.scratchWrite 160 (by decide))
    (h.scratchWrite 176 (by decide)) (h.scratchWrite 144 (by decide)) h.countRead h.indexRead k
  have P : t.pc=0x15835c#64+BitVec.ofNat 64 (4*k.val) := F.2.2.trans
    (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*k.val)) pc)
  have D : ∀ k : Fin 12, (Arm64.decode (standardVectorEntryWords[k.val]'(by simp [standardVectorEntryWords]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,F.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (standardVectorEntryWords[k.val]'(by simp [standardVectorEntryWords])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [P]
    have Q : ∀ k : Fin 12, (0x15835c#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact Q k
  · change t.mem.canExec t.pc 4=true
    rw [P]
    rcases F.1 with E|E|E
    · rw [E]; exact (code j).2
    · rw [E]; exact (AC j).2
    · rw [E]; exact (BC j).2
  · change t.mem.read32 t.pc=_
    rw [P]
    rcases F.1 with E|E|E
    · rw [E]; exact (code j).1
    · rw [E]; exact (AC j).1
    · rw [E]; exact (BC j).1

/-- Every instruction of the measured reference vector initialization is
fetched, including all three scratch stores and both stack reloads. -/
theorem reference_vector_entry_reach (s : State) (src : Nat → Fin 65536) (g : Nat)
    (h : ReferenceVectorEntryMemory s src g) (pc : s.pc=0x15835c)
    (hr : s.status=.Running) (code : ReferenceSliceCode s 0x15835c standardVectorEntryWords)
    (sep : ReferenceScratchCodeSeparated s 0x15835c standardVectorEntryWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords standardVectorEntryWords s) s :=
  fetched_trace _ _ (reference_vector_entry_fetch s src g h pc hr code sep)

#print axioms reference_vector_entry_reach
end StereoApprox.Canonical
