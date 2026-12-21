import CanonicalCallerTrace
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def FallbackSliceCode (s : State) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ j : Fin words.length, s.mem.read32 (base+BitVec.ofNat 64 (4*j.val))=words[j.val] ∧
    s.mem.canExec (base+BitVec.ofNat 64 (4*j.val)) 4=true

private theorem fallback_slice_fetch (s : State) (base : BitVec 64) (words : List (BitVec 32))
    (hr : s.status=.Running) (code : FallbackSliceCode s base words)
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
  · rw [F.2.2]
    exact aligned j
  · rw [F.1,F.2.2]
    exact (code j).2
  · rw [F.1,F.2.2]
    exact (code j).1

theorem fallback_range_fetch (s : State) (pc : s.pc=0x1028f40)
    (hr : s.status=.Running) (code : FallbackSliceCode s 0x1028f40 fallbackRangeWords)
    (hp : s.mem.canRead (s.regs.read 10) 2=true) :
    FetchTrace fallbackRangeWords s := by
  apply fallback_slice_fetch s 0x1028f40 fallbackRangeWords hr code (by decide) (by decide)
  intro j
  let k : Fin 4 := ⟨j.val,by simpa [fallbackRangeWords,callerFallbackControlWords] using j.isLt⟩
  have F := caller_range_prefix_frame s hp k
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

theorem fallback_min_fetch (s : State) (pc : s.pc=0x1028f50)
    (hr : s.status=.Running) (code : FallbackSliceCode s 0x1028f50 fallbackMinWords) :
    FetchTrace fallbackMinWords s := by
  apply fallback_slice_fetch s 0x1028f50 fallbackMinWords hr code (by decide) (by decide)
  intro j
  have H : j.val<3 := by simpa [fallbackMinWords,callerFallbackControlWords] using j.isLt
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases J with J|J|J
  all_goals rw [show j.val=_ from J]
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc] <;> decide
  · change s.pc+4#64=_
    rw [pc] <;> decide
  · change s.pc+4#64+4#64=_
    rw [pc] <;> decide

theorem fallback_advance_fetch (s : State) (pc : s.pc=0x1028f30)
    (hr : s.status=.Running) (code : FallbackSliceCode s 0x1028f30 fallbackAdvanceWords) :
    FetchTrace fallbackAdvanceWords s := by
  apply fallback_slice_fetch s 0x1028f30 fallbackAdvanceWords hr code (by decide) (by decide)
  intro j
  have H : j.val<4 := by simpa [fallbackAdvanceWords,callerFallbackControlWords] using j.isLt
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals rw [show j.val=_ from J]
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc] <;> decide
  · change s.pc+4#64=_
    rw [pc] <;> decide
  · change s.pc+4#64+4#64=_
    rw [pc] <;> decide
  · change s.pc+4#64+4#64+4#64=_
    rw [pc] <;> decide

private theorem slice_code_mem (s t : State) (base : BitVec 64) (ws : List (BitVec 32))
    (hm : t.mem=s.mem) (code : FallbackSliceCode s base ws) : FallbackSliceCode t base ws := by
  intro j
  rw [hm]
  exact code j

theorem fallback_min_reach (s : State) (pc : s.pc=0x1028f50)
    (hr : s.status=.Running) (code : FallbackSliceCode s 0x1028f50 fallbackMinWords)
    (jumpCode : FallbackSliceCode s 0x1028f5c [0x17ffffe2]) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=callerMinBranch s) s := by
  let a := execWords fallbackMinWords s
  have R := fetched_trace fallbackMinWords s (fallback_min_fetch s pc hr code)
  have F : a.mem=s.mem ∧ a.status=s.status := by
    let b := execWords (fallbackMinWords.take 2) s
    change (exec (.bCond .NE (-40#64)) b).mem=s.mem ∧
      (exec (.bCond .NE (-40#64)) b).status=s.status
    change (if !b.pstate.z then b.setPC (b.pc+(-40#64)) else b.advancePC).mem=s.mem ∧
      (if !b.pstate.z then b.setPC (b.pc+(-40#64)) else b.advancePC).status=s.status
    split <;> exact ⟨rfl,rfl⟩
  apply Core.Reach.trans R
  intro t ht
  change t=a at ht
  subst t
  by_cases h : a.pc=0x1028f5c
  · have C := slice_code_mem s a 0x1028f5c [0x17ffffe2] F.1 jumpCode
    have X := C ⟨0,by decide⟩
    have D := fetched_word a 0x17ffffe2 (.b (-120#64)) (by decide) (F.2.trans hr)
      (by rw [h]; decide) (by rw [h]; exact X.2) (by rw [h]; exact X.1)
    refine .step trivial ⟨_,D.1⟩ ?_
    intro u hu
    exact .done ((D.2 u hu).trans (by unfold callerMinBranch; rw [ite_eq_left h]))
  · exact .done (by unfold callerMinBranch; rw [ite_eq_right h])

theorem fallback_dispatch_reach (s : State)
    (pc : s.pc=0x1028f40) (hr : s.status=.Running)
    (rangeCode : FallbackSliceCode s 0x1028f40 fallbackRangeWords)
    (minCode : FallbackSliceCode s 0x1028f50 fallbackMinWords)
    (jumpCode : FallbackSliceCode s 0x1028f5c [0x17ffffe2])
    (d : Fin 65536) (hp : s.mem.canRead (s.regs.read 10) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 10)=(BitVec.ofNat 16 d.val).signExtend 64) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=callerDispatch s) s := by
  let a := execWords fallbackRangeWords s
  have R := fetched_trace fallbackRangeWords s (fallback_range_fetch s pc hr rangeCode hp)
  have F := caller_range_branch s d pc hp hd
  apply Core.Reach.trans R
  intro t ht
  change t=a at ht
  subst t
  by_cases h : a.pc=0x1028f50
  · have S := fallback_min_reach a h (F.2.2.2.1.trans hr)
      (slice_code_mem s a _ _ F.2.2.1 minCode) (slice_code_mem s a _ _ F.2.2.1 jumpCode)
    have E : callerDispatch s=callerMinBranch a := by unfold callerDispatch; rw [ite_eq_left h]
    rw [E]
    exact S
  · exact .done (by unfold callerDispatch; rw [ite_eq_right h])

private theorem fallback_pair_store_other (mem : Memory) (base p : BitVec 64) (v : BitVec 64)
    (h : 8≤(p-base).toNat) : (mem.write64 base v).read8 p=mem.read8 p := by
  have H := congrFun (NoCompiler.ISA.AArch64.Rel.view_write64 mem base v) p
  change (mem.write64 base v).read8 p=_ at H
  rw [H,Machine.Bytes.writeLE_apply _ _ _ (by decide),ite_eq_right (by omega)]
  rfl

private theorem fallback_body_code_transport (s t b : State)
    (BM : b.mem=s.mem) (B : fallbackOutBase b=fallbackOutBase s)
    (code : FallbackSliceCode s 0x1028ee4 callerFallbackWords)
    (sep : ∀ j : Fin 19, ∀ i<4, 12≤
      (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-fallbackOutBase s).toNat)
    (Q : t.mem=s.mem ∨ t.mem=b.mem.write64 (fallbackOutBase b) (b.readVReg64 4)) :
    FallbackSliceCode t 0x1028ee4 callerFallbackWords := by
  intro j
  rcases Q with E|E
  · exact slice_code_mem s t _ _ E code j
  · let p := 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)
    have Read : t.mem.read32 p=s.mem.read32 p := by
      apply read32_preserved
      intro i hi
      rw [E]
      have O : 8≤(p+BitVec.ofNat 64 i-fallbackOutBase b).toNat := by
        rw [B]
        exact Nat.le_trans (by decide : 8≤12) (sep ⟨j.val,by simpa [callerFallbackWords] using j.isLt⟩ i hi)
      exact (fallback_pair_store_other b.mem (fallbackOutBase b) _ (b.readVReg64 4) O).trans
        (congrArg (fun mm : Memory => mm.read8 (p+BitVec.ofNat 64 i)) BM)
    have M : Typed.MemMono b.mem t.mem := by
      rw [E]
      exact Typed.memMono_writeSized b.mem .X64 (fallbackOutBase b) (b.readVReg64 4)
    have X : t.mem.canExec p 4=s.mem.canExec p 4 :=
      (Adequacy.canExec_congr (m:=b.mem) (m':=t.mem) M.1 p 4).trans
        (congrArg (fun mm : Memory => mm.canExec p 4) BM)
    exact ⟨Read.trans (code j).1,X.trans (code j).2⟩

theorem fallback_body_fetch (s : State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackHead s width height x y d m)
    (pc : s.pc=0x1028ee4) (hr : s.status=.Running)
    (code : FallbackSliceCode s 0x1028ee4 callerFallbackWords)
    (sep : ∀ j : Fin 19, ∀ i<4, 12≤
      (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-fallbackOutBase s).toNat) :
    FetchTrace callerFallbackWords s := by
  let a := execWords (callerFallbackDenominatorWords++[0xbd400164]) s
  let b := execWords fallbackArithmeticWords a
  have F := fallback_prefix_frame s h.hr
  have A := fallback_arithmetic_frame a
  have G : b.regs.read 9=a.regs.read 9 := congrArg (fun r : RegFile => r.read 9) A.1
  have B : fallbackOutBase b=fallbackOutBase s :=
    congrArg (fun v : BitVec 64 => v+(-8#64)) (G.trans (F.1 9 (by decide)))
  have P := fallback_arithmetic_prefix_frame s h.hr ⟨13,by decide⟩
  have E : execWords (callerFallbackWords.take 13) s=b := by unfold b a; rw [← exec_append]; rfl
  have BM : b.mem=s.mem := (congrArg State.mem E).symm.trans P.1
  have BS : b.status=s.status := (congrArg State.status E).symm.trans P.2.1
  have BP : b.pc=s.pc+52#64 := (congrArg State.pc E).symm.trans P.2.2
  have W : b.mem.canWrite (fallbackOutBase b) 8=true := by rw [BM,B]; exact h.ho0
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 19 := ⟨j.val,by simpa [callerFallbackWords] using j.isLt⟩
  let t := execWords (callerFallbackWords.take j.val) s
  have D : ∀ k : Fin 19, (Arm64.decode (callerFallbackWords[k.val]'(by simp [callerFallbackWords]))).isSome=true := by decide
  have H := D k
  have Q : (t.mem=s.mem ∨ t.mem=b.mem.write64 (fallbackOutBase b) (b.readVReg64 4)) ∧
      t.status=s.status ∧ t.pc=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
    by_cases hk : k.val≤13
    · have L := fallback_arithmetic_prefix_frame s h.hr ⟨k.val,by omega⟩
      exact ⟨Or.inl L.1,L.2.1,L.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*k.val)) pc)⟩
    · let q : Fin 6 := ⟨k.val-13,by have := k.isLt; omega⟩
      have E : t=execWords (fallbackStoreWords.take q.val) b := by
        have J : k.val=13+q.val := by change k.val=13+(k.val-13); omega
        have K : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 := by have := q.isLt; omega
        unfold t b a
        change execWords (callerFallbackWords.take k.val) s=_
        rw [J,← exec_append,← exec_append]
        rcases K with K|K|K|K|K|K <;> rw [K] <;> rfl
      have L := fallback_store_prefix_frame b W q
      rw [E]
      have N : 4*k.val=52+4*q.val := by change 4*k.val=52+4*(k.val-13); omega
      have PC : b.pc+BitVec.ofNat 64 (4*q.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
        rw [BP,pc,N,BitVec.ofNat_add]
        bv_omega
      exact ⟨L.1.elim (fun e => Or.inl (e.trans BM)) Or.inr,L.2.1.trans BS,L.2.2.trans PC⟩
  have C := fallback_body_code_transport s t b BM B code sep Q.1
  refine ⟨?_,Q.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (callerFallbackWords[k.val]'(by simp [callerFallbackWords])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [Q.2.2]
    have A : ∀ k : Fin 19, (0x1028ee4#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact A k
  · change t.mem.canExec t.pc 4=true
    rw [Q.2.2]
    exact (C j).2
  · change t.mem.read32 t.pc=_
    rw [Q.2.2]
    exact (C j).1

/-- The loaded code for all paths through the fallback iteration. -/
structure FallbackLoopCode (s : State) : Prop where
  body : FallbackSliceCode s 0x1028ee4 callerFallbackWords
  advance : FallbackSliceCode s 0x1028f30 fallbackAdvanceWords
  range : FallbackSliceCode s 0x1028f40 fallbackRangeWords
  minimum : FallbackSliceCode s 0x1028f50 fallbackMinWords
  jump : FallbackSliceCode s 0x1028f5c [0x17ffffe2]

def FallbackLoopCodeSeparated (s : State) (n : Nat) : Prop :=
  ∀ k<n, ∀ j : Fin 31, ∀ i<4, 12≤
    (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (fallbackOutBase s+BitVec.ofNat 64 (12*k))).toNat

private theorem fallback_slice_frame (s t : State) (base : BitVec 64) (ws : List (BitVec 32))
    (code : FallbackSliceCode s base ws) (M : Typed.MemMono s.mem t.mem)
    (frame : ∀ j : Fin ws.length, ∀ i<4,
      t.mem.read8 (base+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=
        s.mem.read8 (base+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)) :
    FallbackSliceCode t base ws := by
  intro j
  let p := base+BitVec.ofNat 64 (4*j.val)
  have B := read32_preserved t.mem s.mem p (frame j)
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) M.1 p 4
  exact ⟨B.trans (code j).1,X.trans (code j).2⟩

private theorem fallback_code_same_mem (s t : State) (hm : t.mem=s.mem)
    (code : FallbackLoopCode s) : FallbackLoopCode t :=
  ⟨slice_code_mem s t _ _ hm code.body,slice_code_mem s t _ _ hm code.advance,
    slice_code_mem s t _ _ hm code.range,slice_code_mem s t _ _ hm code.minimum,
    slice_code_mem s t _ _ hm code.jump⟩

private theorem fallback_code_frame (s t : State) (code : FallbackLoopCode s)
    (M : Typed.MemMono s.mem t.mem)
    (F : ∀ p, 12≤(p-fallbackOutBase s).toNat → t.mem.read8 p=s.mem.read8 p)
    (sep : FallbackLoopCodeSeparated s 1) : FallbackLoopCode t := by
  have H (j : Fin 31) (i : Nat) (hi : i<4) :
      t.mem.read8 (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=
        s.mem.read8 (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i) := by
    apply F
    simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep 0 (by omega) j i hi
  refine ⟨fallback_slice_frame s t _ _ code.body M ?_,
    fallback_slice_frame s t _ _ code.advance M ?_,
    fallback_slice_frame s t _ _ code.range M ?_,
    fallback_slice_frame s t _ _ code.minimum M ?_,
    fallback_slice_frame s t _ _ code.jump M ?_⟩
  · intro j i hi
    have J : j.val<19 := by simpa [callerFallbackWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨0+j.val,by omega⟩
    have E : 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(0+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change t.mem.read8 (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=s.mem.read8 (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)
    rw [E]
    exact H k i hi
  · intro j i hi
    have J : j.val<4 := by simpa [fallbackAdvanceWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨19+j.val,by omega⟩
    have E : 0x1028f30#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(19+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change t.mem.read8 (0x1028f30#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=s.mem.read8 (0x1028f30#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)
    rw [E]
    exact H k i hi
  · intro j i hi
    have J : j.val<4 := by simpa [fallbackRangeWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨23+j.val,by omega⟩
    have E : 0x1028f40#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(23+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change t.mem.read8 (0x1028f40#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=s.mem.read8 (0x1028f40#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)
    rw [E]
    exact H k i hi
  · intro j i hi
    have J : j.val<3 := by simpa [fallbackMinWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨27+j.val,by omega⟩
    have E : 0x1028f50#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(27+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change t.mem.read8 (0x1028f50#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=s.mem.read8 (0x1028f50#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)
    rw [E]
    exact H k i hi
  · intro j i hi
    have J : j.val<1 := by simp
    let k : Fin 31 := ⟨30+j.val,by omega⟩
    have E : 0x1028f5c#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(30+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change t.mem.read8 (0x1028f5c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)=s.mem.read8 (0x1028f5c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i)
    rw [E]
    exact H k i hi

private theorem fallback_replacement_mono_status (s : State) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : FallbackHead s width height x y d m) :
    let t := execWords callerFallbackWords s
    Typed.MemMono s.mem t.mem ∧ t.status=s.status := by
  let b := execWords (callerFallbackDenominatorWords++[0xbd400164]) s
  let c := execWords fallbackArithmeticWords b
  have P := fallback_prefix s width height x y d m h
  have A := fallback_arithmetic_frame b
  have base : fallbackOutBase c=fallbackOutBase b := by unfold fallbackOutBase; rw [A.1]
  have hc0 : c.mem.canWrite (fallbackOutBase c) 8=true := by rw [A.2.1,base]; exact P.1.ho0
  have hc1 : c.mem.canWrite (c.regs.read 9) 4=true := by rw [A.2.1,A.1]; exact P.1.ho1
  have M : c.mem=s.mem := A.2.1.trans P.2.2
  have CE : execWords (callerFallbackWords.take 13) s=c := by unfold c b; rw [← exec_append]; rfl
  have ST : c.status=s.status := (congrArg State.status CE).symm.trans (fallback_arithmetic_prefix_frame s h.hr ⟨13,by decide⟩).2.1
  let t := execWords callerFallbackWords s
  have E : t=execWords fallbackStoreWords c := by unfold t c b; rw [← exec_append,← exec_append]; rfl
  have L (q : State) (p0 : q.mem.canWrite (fallbackOutBase q) 8=true)
      (p1 : q.mem.canWrite (q.regs.read 9) 4=true) :
      let u := execWords fallbackStoreWords q
      Typed.MemMono q.mem u.mem ∧ u.status=q.status := by
    have H := fallback_store_effect_live q p0 p1
    let mm := q.mem.writeSized .X64 (fallbackOutBase q) (q.readVReg64 4)
    have Q0 := Typed.memMono_writeSized q.mem .X64 (fallbackOutBase q) (q.readVReg64 4)
    have Q1 := Typed.memMono_writeSized mm .W32 (q.regs.read 9) ((fallbackSelectedZ q).zeroExtend 64)
    have Q : Typed.MemMono q.mem (fallbackStored q) := by
      simpa only [mm,fallbackStored,Memory.writeSized,show ∀ v : BitVec 32, (v.zeroExtend 64).truncate 32=v by intro v; simp] using Q0.trans Q1
    exact ⟨by rw [H.1]; exact Q,H.2.1⟩
  have LM := L c hc0 hc1
  have MM : Typed.MemMono s.mem c.mem := ⟨fun p => congrArg (fun mm : Memory => mm.perm p) M,
    fun p hp => (congrArg (fun mm : Memory => mm.isLazyFree p) M) ▸ hp⟩
  have TM : Typed.MemMono c.mem t.mem := by
    have ME : t.mem=(execWords fallbackStoreWords c).mem := congrArg State.mem E
    exact Eq.mpr (congrArg (fun mm : Memory => Typed.MemMono c.mem mm) ME) LM.1
  exact ⟨MM.trans TM,(congrArg State.status E).trans (LM.2.trans ST)⟩

theorem fallback_iteration_reach (s : State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackLoopHead s width height x y d m)
    (hr : s.status=.Running) (code : FallbackLoopCode s) (sep : FallbackLoopCodeSeparated s 1) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=fallbackStep s) s ∧
    Typed.MemMono s.mem (fallbackStep s).mem ∧ (fallbackStep s).status=s.status := by
  let a := callerDispatch s
  let b := fallbackBodyOrSkip s
  have D := caller_dispatch s d m h.pc h.readSrc h.src h.min
  have R := fallback_dispatch_reach s h.pc hr code.range code.minimum code.jump d h.readSrc h.src
  have AC := fallback_code_same_mem s a D.2.2.2.1 code
  have AR : a.status=.Running := D.2.2.2.2.1.trans hr
  have AB : fallbackOutBase a=fallbackOutBase s := by
    unfold fallbackOutBase
    rw [D.2.2.2.2.2.1 9 (by decide) (by decide) (by decide)]
  have H := fallback_dispatch_head s width height x y d m h
  have B := fallback_body_or_skip s width height x y d m h
  have BR : Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=b) a ∧
      Typed.MemMono s.mem b.mem ∧ b.status=s.status := by
    by_cases hp : a.pc=0x1028ee4
    · have S : ∀ j : Fin 19, ∀ i<4, 12≤
          (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-fallbackOutBase a).toNat := by
        intro j i hi
        rw [AB]
        simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep 0 (by omega) ⟨j.val,by have := j.isLt; omega⟩ i hi
      have F := fetched_trace callerFallbackWords a (fallback_body_fetch a width height x y d m H hp AR AC.body S)
      have M := fallback_replacement_mono_status a width height x y d m H
      have E : b=execWords callerFallbackWords a := by unfold b fallbackBodyOrSkip; rw [ite_eq_left hp]
      have AM : Typed.MemMono s.mem a.mem := by rw [D.2.2.2.1]; exact Typed.MemMono.refl _
      rw [E]
      exact ⟨F,AM.trans M.1,M.2.trans D.2.2.2.2.1⟩
    · have E : b=a := by unfold b fallbackBodyOrSkip; rw [ite_eq_right hp]
      rw [E]
      exact ⟨.done rfl,by rw [D.2.2.2.1]; exact Typed.MemMono.refl _,D.2.2.2.2.1⟩
  have BC := fallback_code_frame s b code BR.2.1 B.1.2.2.2 sep
  have A := fetched_trace fallbackAdvanceWords b
    (fallback_advance_fetch b B.2.2.2.2 (BR.2.2.trans hr) BC.advance)
  have M : (fallbackStep s).mem=b.mem := (fallback_advance b B.2.2.2.2).2.2.2.1
  have advanceStatus (b : State) : (execWords fallbackAdvanceWords b).status=b.status := by
    let q := execWords (fallbackAdvanceWords.take 3) b
    change (exec (.bCond .EQ (-984#64)) q).status=_
    change (if q.pstate.z then q.setPC (q.pc+(-984#64)) else q.advancePC).status=_
    split <;> rfl
  have Status : (fallbackStep s).status=b.status := advanceStatus b
  have MM : Typed.MemMono s.mem (fallbackStep s).mem := Eq.mpr (congrArg (fun mm : Memory => Typed.MemMono s.mem mm) M) BR.2.1
  refine ⟨?_,MM,Status.trans BR.2.2⟩
  apply Core.Reach.trans R
  intro t ht
  change t=a at ht
  subst t
  apply Core.Reach.trans BR.1
  intro t ht
  change t=b at ht
  subst t
  exact A

private theorem fallback_sep_tail (s t : State) (n : Nat)
    (base : fallbackOutBase t=fallbackOutBase s+12#64)
    (sep : FallbackLoopCodeSeparated s (n+1)) : FallbackLoopCodeSeparated t n := by
  intro k hk j i hi
  have E : fallbackOutBase t+BitVec.ofNat 64 (12*k)=
      fallbackOutBase s+BitVec.ofNat 64 (12*(k+1)) := by
    rw [base,show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets,show 12+12*k=12*(k+1) by omega]
  rw [E]
  exact sep (k+1) (by omega) j i hi

theorem fallback_suffix_reach (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : State)
    (hs : start+n≤width.val) (h : FallbackSuffix width height y m src start n s)
    (hr : s.status=.Running) (code : FallbackLoopCode s) (sep : FallbackLoopCodeSeparated s n) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN fallbackStep n s) s := by
  induction n generalizing start s with
  | zero => exact .done rfl
  | succ n ih =>
    have hx : start<2592 := by have := width.isLt; omega
    have H := fallback_suffix_head width height y m src start n s hx h
    have S : FallbackLoopCodeSeparated s 1 := by
      intro k hk j i hi
      exact sep k (by omega) j i hi
    have R := fallback_iteration_reach s width height ⟨start,hx⟩ y (src start) m H hr code S
    cases n with
    | zero => exact R.1
    | succ n =>
      let t := fallbackStep s
      have N := fallback_suffix_next width height y m src start (n+1) s (by omega) (by omega) h
      have F := fallback_step s width height ⟨start,hx⟩ y (src start) m H
      have C := fallback_code_frame s t code R.2.1 F.1.other S
      have T := fallback_sep_tail s t (n+1) F.1.next sep
      apply Core.Reach.trans R.1
      intro u hu
      subst u
      exact ih (start+1) t (by omega) N (R.2.2.trans hr) C T

#print axioms fallback_suffix_reach
#print axioms fallback_dispatch_reach
end StereoApprox.Canonical
