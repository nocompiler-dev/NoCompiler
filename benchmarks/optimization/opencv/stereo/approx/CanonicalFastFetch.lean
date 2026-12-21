import CanonicalFastReturn

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row

/-- Loaded executable words for the measured vector body before ST3. -/
def FastVectorBodyCode (s : Arm64.State) : Prop :=
  ∀ j : Fin 20, s.mem.read32 (0x105cc#64+BitVec.ofNat 64 (4*j.val)) =
    vector64Body[j.val]'(by simp [vector64Body]) ∧
    s.mem.canExec (0x105cc#64+BitVec.ofNat 64 (4*j.val)) 4=true

theorem fast_vector_body_fetch (s : Arm64.State)
    (pc : s.pc=0x105cc) (hr : s.status=.Running) (code : FastVectorBodyCode s)
    (hw : s.mem.canRead (s.regs.read 10) 16=true)
    (hx : s.mem.canRead (s.regs.read 11) 16=true) :
    FetchTrace vector64Body s := by
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 20 := ⟨j.val,by simpa [vector64Body] using j.isLt⟩
  let t := execWords (vector64Body.take j.val) s
  have F := vector64_body_prefix_frame s hw hx ⟨k.val,by have := k.isLt; omega⟩
  have P : t.pc=0x105cc#64+BitVec.ofNat 64 (4*k.val) := F.2.1.trans (by rw [pc]; rfl)
  have D : ∀ j : Fin 20, (Arm64.decode (vector64Body[j.val]'(by simp [vector64Body]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,F.2.2.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (vector64Body[k.val]'(by simp [vector64Body])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [P]
    have A : ∀ j : Fin 20, (0x105cc#64+BitVec.ofNat 64 (4*j.val)).toNat%4=0 := by decide
    exact A k
  · change t.mem.canExec t.pc 4=true
    rw [F.1,P]
    exact (code k).2
  · change t.mem.read32 t.pc=_
    rw [F.1,P]
    exact (code k).1

theorem fast_vector_body_reach (s : Arm64.State)
    (pc : s.pc=0x105cc) (hr : s.status=.Running) (code : FastVectorBodyCode s)
    (hw : s.mem.canRead (s.regs.read 10) 16=true)
    (hx : s.mem.canRead (s.regs.read 11) 16=true) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords vector64Body s) s :=
  fetched_trace _ _ (fast_vector_body_fetch s pc hr code hw hx)

/-- Loaded bytes of the complete 23-instruction vector iteration. -/
def FastVectorCode (s : Arm64.State) : Prop :=
  ∀ j : Fin 23, s.mem.read32 (0x105cc#64+BitVec.ofNat 64 (4*j.val)) =
    vector64Iteration[j.val]'(by simp [vector64Iteration,vector64Block,vector64Body,vector64Control]) ∧
    s.mem.canExec (0x105cc#64+BitVec.ofNat 64 (4*j.val)) 4=true

theorem fast_vector_iteration_fetch (s : Arm64.State)
    (pc : s.pc=0x105cc) (hr : s.status=.Running) (code : FastVectorCode s)
    (hw : s.mem.canRead (s.regs.read 10) 16=true)
    (hx : s.mem.canRead (s.regs.read 11) 16=true)
    (ho : s.mem.canWrite (s.regs.read 12) 48=true)
    (sep : ∀ j : Fin 23, ∀ i<4, 48≤
      (0x105cc#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 12).toNat) :
    FetchTrace vector64Iteration s := by
  let b := execWords vector64Block s
  have B := vector64_block_frame s hw hx ho
  have M := vector64_block_mono s hw hx ho
  have C : FastVectorCode b := by
    intro j
    refine ⟨?_,?_⟩
    · rw [← (code j).1]
      exact read32_preserved _ _ _ (fun i hi => B.other _ (sep j i hi))
    · rw [Adequacy.canExec_congr M.1]
      exact (code j).2
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 23 := ⟨j.val,by simpa [vector64Iteration,vector64Block,vector64Body,vector64Control] using j.isLt⟩
  let t := execWords (vector64Iteration.take j.val) s
  have D : ∀ j : Fin 23, (Arm64.decode (vector64Iteration[j.val]'(by simp [vector64Iteration,vector64Block,vector64Body,vector64Control]))).isSome=true := by decide
  have H := D k
  have P : t.pc=0x105cc#64+BitVec.ofNat 64 (4*k.val) := by
    by_cases h : k.val≤20
    · have E : t=execWords (vector64Body.take k.val) s := by
        unfold t
        change execWords ((vector64Body++[0x4c9f4985]++vector64Control).take k.val) s=_
        rw [List.take_append_of_le_length, List.take_append_of_le_length] <;> simp [vector64Body] <;> omega
      rw [E,(vector64_body_prefix_frame s hw hx ⟨k.val,by omega⟩).2.1,pc]
      rfl
    · have J : k.val=21 ∨ k.val=22 := by have := k.isLt; omega
      rcases J with J|J
      · have E : t=b := by unfold t b; change execWords (vector64Iteration.take k.val) s=_; rw [J]; rfl
        rw [E,B.pc,pc,J]; decide
      · have E : t=execWords [0xf10011ad] b := by
          unfold t b
          change execWords (vector64Iteration.take k.val) s=_
          rw [J,← exec_append]; rfl
        rw [E]
        change b.pc+4#64=_
        rw [B.pc,pc,J]; decide
  have Q : (t.mem=s.mem ∨ t.mem=b.mem) ∧ t.status=s.status := by
    by_cases h : k.val≤20
    · have E : t=execWords (vector64Body.take k.val) s := by
        unfold t
        change execWords ((vector64Body++[0x4c9f4985]++vector64Control).take k.val) s=_
        rw [List.take_append_of_le_length,List.take_append_of_le_length] <;> simp [vector64Body] <;> omega
      rw [E]
      have F := vector64_body_prefix_frame s hw hx ⟨k.val,by omega⟩
      exact ⟨Or.inl F.1,F.2.2⟩
    · have J : k.val=21 ∨ k.val=22 := by have := k.isLt; omega
      rcases J with J|J
      · have E : t=b := by unfold t b; change execWords (vector64Iteration.take k.val) s=_; rw [J]; rfl
        exact ⟨Or.inr (congrArg State.mem E), (congrArg State.status E).trans B.status⟩
      · have E : t=execWords [0xf10011ad] b := by
          unfold t b
          change execWords (vector64Iteration.take k.val) s=_
          rw [J,← exec_append]; rfl
        rw [E]
        exact ⟨Or.inr rfl,B.status⟩
  refine ⟨?_,Q.2.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (vector64Iteration[k.val]'(by simp [vector64Iteration,vector64Block,vector64Body,vector64Control])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [P]
    have E : ∀ j : Fin 23, (0x105cc#64+BitVec.ofNat 64 (4*j.val)).toNat%4=0 := by decide
    exact E k
  · change t.mem.canExec t.pc 4=true
    rw [P]
    rcases Q.1 with E|E
    · rw [E]; exact (code k).2
    · rw [E]; exact (C k).2
  · change t.mem.read32 t.pc=_
    rw [P]
    rcases Q.1 with E|E
    · rw [E]; exact (code k).1
    · rw [E]; exact (C k).1

theorem fast_vector_iteration_reach (s : Arm64.State)
    (pc : s.pc=0x105cc) (hr : s.status=.Running) (code : FastVectorCode s)
    (hw : s.mem.canRead (s.regs.read 10) 16=true)
    (hx : s.mem.canRead (s.regs.read 11) 16=true)
    (ho : s.mem.canWrite (s.regs.read 12) 48=true)
    (sep : ∀ j : Fin 23, ∀ i<4, 48≤
      (0x105cc#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 12).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=vectorLeft s) s :=
  fetched_trace _ _ (fast_vector_iteration_fetch s pc hr code hw hx ho sep)

end StereoApprox.Canonical
