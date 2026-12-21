import CanonicalFastReturn

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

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

def FastVectorCodeSeparated (n : Nat) (s : Arm64.State) : Prop :=
  ∀ k<n, ∀ j : Fin 23, ∀ i<4, 48≤
    (0x105cc#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (vBase s+BitVec.ofNat 64 (48*k))).toNat

/-- Fetched execution of the complete counted vector phase from a single
data and loaded-code invariant. -/
theorem fast_vector_suffix_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+4*n≤width.val) (h : FastVectorSuffix width height y src m start n s)
    (hr : s.status=.Running) (code : FastVectorCode s) (sep : FastVectorCodeSeparated n s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN vectorLeft n s) s := by
  induction n generalizing start s with
  | zero => exact .done rfl
  | succ n ih =>
    have H := fast_vector_suffix_head width height y src m start n s h
    have S : ∀ j : Fin 23, ∀ i<4, 48≤
        (0x105cc#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 12).toNat := by
      intro j i hi
      simpa [vBase] using sep 0 (by omega) j i hi
    have R := fast_vector_iteration_reach s h.pc hr code H.hw H.hx H.ho S
    cases n with
    | zero => exact R
    | succ n =>
      let t := vectorLeft s
      have F := vector64_iteration_frame s h.pc (vector64_block_frame s H.hw H.hx H.ho)
      have M := vector64_iteration_mono s H.hw H.hx H.ho
      change Typed.MemMono s.mem t.mem at M
      have C : FastVectorCode t := by
        intro j
        refine ⟨?_,?_⟩
        · rw [← (code j).1]
          exact read32_preserved _ _ _ (fun i hi => F.other _ (S j i hi))
        · rw [Adequacy.canExec_congr M.1]
          exact (code j).2
      have O : vBase t=vBase s+48#64 := by
        change (execWords vector64Iteration s).regs.read 12=_
        rw [F.regs]; rfl
      have T : FastVectorCodeSeparated (n+1) t := by
        intro k hk j i hi
        have E : vBase t+BitVec.ofNat 64 (48*k)=vBase s+BitVec.ofNat 64 (48*(k+1)) := by
          rw [O,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
          bv_omega
        rw [E]
        exact sep (k+1) (by omega) j i hi
      have N := fast_vector_suffix_next width height y src m start (n+1) s (by omega) (by omega) h
      apply Core.Reach.trans R
      intro u hu
      subst u
      exact ih (start+4) t (by omega) N (F.status.trans hr) C T

#print axioms fast_vector_suffix_reach
/-- Loaded bytes of the complete 14-instruction scalar iteration. -/
def FastScalarCode (s : Arm64.State) : Prop :=
  ∀ j : Fin 14, s.mem.read32 (0x1064c#64+BitVec.ofNat 64 (4*j.val)) =
    scalar64Iteration[j.val]'(by simp [scalar64Iteration,scalar64Block,scalar64Body,scalar64Store,scalar64Control]) ∧
    s.mem.canExec (0x1064c#64+BitVec.ofNat 64 (4*j.val)) 4=true

theorem fast_scalar_iteration_fetch (s : Arm64.State)
    (pc : s.pc=0x1064c) (hr : s.status=.Running) (code : FastScalarCode s)
    (hw : s.mem.canRead (s.regs.read 12) 4=true)
    (hx : s.mem.canRead (s.regs.read 10) 4=true)
    (ho0 : s.mem.canWrite (sBase s) 8=true)
    (ho1 : s.mem.canWrite (s.regs.read 11) 4=true)
    (sep : ∀ j : Fin 14, ∀ i<4, 12≤
      (0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-sBase s).toNat) :
    FetchTrace scalar64Iteration s := by
  let a := execWords scalar64Body s
  let u := execWords [0xfc1f8164] a
  let b := execWords scalar64Block s
  have B := scalar64_block_frame s hw hx ho0 ho1
  have M := scalar64_block_mono s hw hx ho0 ho1
  have A := scalar64_body_frame s hw hx
  have AR : a.regs.read 11=s.regs.read 11 := by
    change (execWords scalar64Body s).regs.read 11=_
    rw [A.2.1]; rfl
  have AP : a.mem.canWrite (a.regs.read 11+(-8#64)) 8=true := by
    rw [A.1,AR]; exact ho0
  have U := store64_first_frame a AP
  have AM : a.mem=s.mem := A.1
  have UE : u.mem=a.mem.write64 (a.regs.read 11+(-8#64)) (a.readVReg64 4) := U.1
  have UC : FastScalarCode u := by
    have K (q r : State) (qm : q.mem=s.mem) (qr : q.regs.read 11=s.regs.read 11)
        (rm : r.mem=q.mem.write64 (q.regs.read 11+(-8#64)) (q.readVReg64 4)) : FastScalarCode r := by
      intro j
      refine ⟨?_,?_⟩
      · rw [← (code j).1]
        apply read32_preserved
        intro i hi
        rw [rm]
        have D : 8≤(0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-(q.regs.read 11+(-8#64))).toNat := by
          rw [qr]
          exact Nat.le_trans (by decide : 8≤12) (sep j i hi)
        exact (store64_first_other q _ D).trans (congrArg (fun mm : Memory => mm.read8 _) qm)
      · have M : Typed.MemMono q.mem r.mem := by
          rw [rm]
          exact Typed.memMono_writeSized q.mem .X64 (q.regs.read 11+(-8#64)) (q.readVReg64 4)
        rw [Adequacy.canExec_congr M.1,qm]
        exact (code j).2
    exact K a u AM AR UE
  have C : FastScalarCode b := by
    intro j
    refine ⟨?_,?_⟩
    · rw [← (code j).1]
      exact read32_preserved _ _ _ (fun i hi => B.other _ (sep j i hi))
    · rw [Adequacy.canExec_congr M.1]
      exact (code j).2
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 14 := ⟨j.val,by simpa [scalar64Iteration,scalar64Block,scalar64Body,scalar64Store,scalar64Control] using j.isLt⟩
  let t := execWords (scalar64Iteration.take j.val) s
  have D : ∀ j : Fin 14, (Arm64.decode (scalar64Iteration[j.val]'(by simp [scalar64Iteration,scalar64Block,scalar64Body,scalar64Store,scalar64Control]))).isSome=true := by decide
  have H := D k
  have P : t.pc=0x1064c#64+BitVec.ofNat 64 (4*k.val) := by
    by_cases h : k.val≤10
    · have E : t=execWords (scalar64Body.take k.val) s := by
        unfold t
        change execWords ((scalar64Body++scalar64Store++scalar64Control).take k.val) s=_
        rw [List.take_append_of_le_length, List.take_append_of_le_length] <;> simp [scalar64Body,scalar64Store] <;> omega
      rw [E,(scalar64_body_prefix_frame s hw hx ⟨k.val,by omega⟩).2.1,pc]
      rfl
    · have J : k.val=11 ∨ k.val=12 ∨ k.val=13 := by have := k.isLt; omega
      rcases J with J|J|J
      · have E : t=u := by
          unfold t u a
          change execWords (scalar64Iteration.take k.val) s=_
          rw [J,← exec_append]; rfl
        rw [E]
        have UP : u.pc=a.pc+4#64 := U.2.1
        rw [UP]
        rw [A.2.2.1,pc,J]; decide
      · have E : t=b := by unfold t b; change execWords (scalar64Iteration.take k.val) s=_; rw [J]; rfl
        rw [E,B.pc,pc,J]; decide
      · have E : t=execWords [0xf1000508] b := by
          unfold t b
          change execWords (scalar64Iteration.take k.val) s=_
          rw [J,← exec_append]; rfl
        rw [E]
        change b.pc+4#64=_
        rw [B.pc,pc,J]; decide
  have Q : (t.mem=s.mem ∨ t.mem=u.mem ∨ t.mem=b.mem) ∧ t.status=s.status := by
    by_cases h : k.val≤10
    · have E : t=execWords (scalar64Body.take k.val) s := by
        unfold t
        change execWords ((scalar64Body++scalar64Store++scalar64Control).take k.val) s=_
        rw [List.take_append_of_le_length,List.take_append_of_le_length] <;> simp [scalar64Body,scalar64Store] <;> omega
      rw [E]
      have F := scalar64_body_prefix_frame s hw hx ⟨k.val,by omega⟩
      exact ⟨Or.inl F.1,F.2.2⟩
    · have J : k.val=11 ∨ k.val=12 ∨ k.val=13 := by have := k.isLt; omega
      rcases J with J|J|J
      · have E : t=u := by
          unfold t u a
          change execWords (scalar64Iteration.take k.val) s=_
          rw [J,← exec_append]; rfl
        rw [E]
        have US : u.status=a.status := U.2.2
        exact ⟨Or.inr (Or.inl rfl),US.trans A.2.2.2⟩
      · have E : t=b := by unfold t b; change execWords (scalar64Iteration.take k.val) s=_; rw [J]; rfl
        exact ⟨Or.inr (Or.inr (congrArg State.mem E)), (congrArg State.status E).trans B.status⟩
      · have E : t=execWords [0xf1000508] b := by
          unfold t b
          change execWords (scalar64Iteration.take k.val) s=_
          rw [J,← exec_append]; rfl
        rw [E]
        exact ⟨Or.inr (Or.inr rfl),B.status⟩
  refine ⟨?_,Q.2.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (scalar64Iteration[k.val]'(by simp [scalar64Iteration,scalar64Block,scalar64Body,scalar64Store,scalar64Control])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [P]
    have E : ∀ j : Fin 14, (0x1064c#64+BitVec.ofNat 64 (4*j.val)).toNat%4=0 := by decide
    exact E k
  · change t.mem.canExec t.pc 4=true
    rw [P]
    rcases Q.1 with E|E|E
    · rw [E]; exact (code k).2
    · rw [E]; exact (UC k).2
    · rw [E]; exact (C k).2
  · change t.mem.read32 t.pc=_
    rw [P]
    rcases Q.1 with E|E|E
    · rw [E]; exact (code k).1
    · rw [E]; exact (UC k).1
    · rw [E]; exact (C k).1

theorem fast_scalar_iteration_reach (s : Arm64.State)
    (pc : s.pc=0x1064c) (hr : s.status=.Running) (code : FastScalarCode s)
    (hw : s.mem.canRead (s.regs.read 12) 4=true)
    (hx : s.mem.canRead (s.regs.read 10) 4=true)
    (ho0 : s.mem.canWrite (sBase s) 8=true)
    (ho1 : s.mem.canWrite (s.regs.read 11) 4=true)
    (sep : ∀ j : Fin 14, ∀ i<4, 12≤
      (0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-sBase s).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=scalarLeft s) s :=
  fetched_trace _ _ (fast_scalar_iteration_fetch s pc hr code hw hx ho0 ho1 sep)

def FastScalarCodeSeparated (n : Nat) (s : Arm64.State) : Prop :=
  ∀ k<n, ∀ j : Fin 14, ∀ i<4, 12≤
    (0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (sBase s+BitVec.ofNat 64 (12*k))).toNat

private theorem counted_reach (step : State → State) (inv : Nat → Nat → State → Prop)
    (stride : Nat)
    (one : ∀ start n s, inv start (n+1) s →
      Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=step s) s)
    (next : ∀ start n s, inv start (n+2) s → inv (start+stride) (n+1) (step s))
    (start n : Nat) (s : State) (h : inv start n s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=runN step n s) s := by
  induction n generalizing start s with
  | zero => exact .done rfl
  | succ n ih =>
    have R := one start n s h
    cases n with
    | zero => exact R
    | succ n =>
      apply Core.Reach.trans R
      intro t ht
      subst t
      exact ih (start+stride) (step s) (next start n s h)

private theorem scalar_code_preserved (s t : State)
    (code : FastScalarCode s)
    (other : ∀ p, 12≤(p-sBase s).toNat → t.mem.read8 p=s.mem.read8 p)
    (M : Typed.MemMono s.mem t.mem)
    (S : ∀ j : Fin 14, ∀ i<4, 12≤
      (0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-sBase s).toNat) :
    FastScalarCode t := by
  intro j
  let p := 0x1064c#64+BitVec.ofNat 64 (4*j.val)
  have B : t.mem.read32 p=s.mem.read32 p := read32_preserved t.mem s.mem p (fun i hi => other _ (S j i hi))
  have X : t.mem.canExec p 4=s.mem.canExec p 4 := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) M.1 p 4
  exact ⟨B.trans (code j).1,X.trans (code j).2⟩

private theorem scalar_code_transport (s t : State) (n : Nat)
    (code : FastScalarCode s) (sep : FastScalarCodeSeparated (n+2) s)
    (F : PhaseFrame sBase sCount64 12 1 0x1064c 0x10684 s t)
    (M : Typed.MemMono s.mem t.mem) :
    FastScalarCode t ∧ FastScalarCodeSeparated (n+1) t := by
  have S : ∀ j : Fin 14, ∀ i<4, 12≤
      (0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-sBase s).toNat := by
    intro j i hi
    have H := sep 0 (by omega) j i hi
    simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using H
  have C := scalar_code_preserved s t code F.other M S
  have O : sBase t=sBase s+12#64 := F.base_next
  have T : FastScalarCodeSeparated (n+1) t := by
    intro k hk j i hi
    have E : sBase t+BitVec.ofNat 64 (12*k)=sBase s+BitVec.ofNat 64 (12*(k+1)) := by
      calc
        sBase t+BitVec.ofNat 64 (12*k) = sBase s+12#64+BitVec.ofNat 64 (12*k) := congrArg (fun base : BitVec 64 => base+BitVec.ofNat 64 (12*k)) O
        _ = _ := by rw [show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets,show 12+12*k=12*(k+1) by omega]
    rw [E]
    exact sep (k+1) (by omega) j i hi
  exact ⟨C,T⟩

private theorem scalar_suffix_code_next (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : State)
    (hs : start+(n+2)≤width.val)
    (h : FastScalarSuffix width height y src m start (n+2) s)
    (hr : s.status=.Running) (code : FastScalarCode s) (sep : FastScalarCodeSeparated (n+2) s) :
    FastScalarSuffix width height y src m (start+1) (n+1) (scalarLeft s) ∧
    (scalarLeft s).status=.Running ∧ FastScalarCode (scalarLeft s) ∧ FastScalarCodeSeparated (n+1) (scalarLeft s) := by
  have H := fast_scalar_suffix_head width height y src m start (n+1) s h
  let t := scalarLeft s
  have F := scalar64_phase_frame s h.pc (scalar64_block_frame s H.hw H.hx H.ho0 H.ho1)
  have M := scalar64_iteration_mono s H.hw H.hx H.ho0 H.ho1
  change Typed.MemMono s.mem t.mem at M
  have CT := scalar_code_transport s t n code sep F M
  have N := fast_scalar_suffix_next width height y src m start (n+1) s (by omega) (by omega) h
  exact ⟨N,F.status.trans hr,CT.1,CT.2⟩


/-- Fetched execution of the complete counted scalar phase from a single
data and loaded-code invariant. -/
theorem fast_scalar_suffix_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n≤width.val) (h : FastScalarSuffix width height y src m start n s)
    (hr : s.status=.Running) (code : FastScalarCode s) (sep : FastScalarCodeSeparated n s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN scalarLeft n s) s := by
  let inv (start n : Nat) (s : State) : Prop :=
    start+n≤width.val ∧ FastScalarSuffix width height y src m start n s ∧
      s.status=.Running ∧ FastScalarCode s ∧ FastScalarCodeSeparated n s
  have one : ∀ start n s, inv start (n+1) s →
      Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=scalarLeft s) s := by
    intro start n s I
    obtain ⟨hs,h,hr,code,sep⟩ := I
    have H := fast_scalar_suffix_head width height y src m start n s h
    have S : ∀ j : Fin 14, ∀ i<4, 12≤
        (0x1064c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-sBase s).toNat := by
      intro j i hi
      have J := sep 0 (by omega) j i hi
      simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using J
    exact fast_scalar_iteration_reach s h.pc hr code H.hw H.hx H.ho0 H.ho1 S
  have next : ∀ start n s, inv start (n+2) s → inv (start+1) (n+1) (scalarLeft s) := by
    intro start n s I
    obtain ⟨hs,h,hr,code,sep⟩ := I
    exact ⟨by omega,scalar_suffix_code_next width height y src m start n s hs h hr code sep⟩
  exact counted_reach scalarLeft inv 1 one next start n s ⟨hs,h,hr,code,sep⟩

#print axioms fast_scalar_suffix_reach
end StereoApprox.Canonical
