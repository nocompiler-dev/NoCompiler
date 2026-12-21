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

#print axioms fallback_dispatch_reach
end StereoApprox.Canonical
