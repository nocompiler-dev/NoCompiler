import CanonicalCallerSuffix
import CanonicalCallerLoop
import RowCallerLive

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def callerOuterLive (s : State) :=
  (s.sp,s.regs.read 19,s.regs.read 20,s.regs.read 21,s.regs.read 22,s.regs.read 23,
    s.regs.read 25,s.regs.read 26,s.regs.read 27,s.regs.read 28,s.regs.read 29,kernelLiveSIMD s)

private theorem outer_live_pc (s : State) (p : BitVec 64) :
    callerOuterLive (s.setPC p)=callerOuterLive s := rfl

private theorem outer_live_next (s : State) :
    callerOuterLive s.advancePC=callerOuterLive s := rfl

def fallbackOuterWords := callerFallbackWords ++ callerFallbackControlWords ++ callerReturnWords ++ callerFallbackSetupWords

private theorem fallback_outer_word (s : State) (w : BitVec 32) (hw : w∈fallbackOuterWords) :
    callerOuterLive (execWords [w] s)=callerOuterLive s := by
  rw [show fallbackOuterWords=[0x12003d8c, 0x13003d8c, 0x1e620182, 0x1e6d0843, 0xbd400164, 0x1e22c084, 0x6e180424, 0x1e6319c3, 0x4fc39084, 0x0e616884, 0x9e6702a5, 0x1e650863, 0x1e624063, 0x1e622000, 0x91000718, 0xfc1f8124, 0x1e270322, 0x1e230c42, 0xbd000122, 0x91003129, 0x9100116b, 0xf1000508, 0x54ffe140, 0x78c0254c, 0x5100418d, 0x713fc1bf, 0x54fffcc8, 0x1e630182, 0x1e622000, 0x54fffec1, 0x17ffffe2, 0xb9400ec3, 0x1400005c, 0x7100047f, 0x54ffe56b, 0xfc5c83a0, 0x3dc023e1, 0x1e22c021, 0x2a0303e8, 0xf9402fe9, 0x91002129, 0xa9472beb, 0x9b1c296a, 0xaa1303eb, 0x14000018] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w
  · rfl
  · rfl
  · rfl
  · rfl
  · change callerOuterLive (if !(s.mem.canRead (s.regs.read 11+0#64) 4) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change callerOuterLive (if !(s.mem.canWrite (s.regs.read 9+(-8#64)) 8) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · change callerOuterLive (if !(s.mem.canWrite (s.regs.read 9+0#64) 4) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · rfl
  · change callerOuterLive (if s.pstate.z then s.setPC (s.pc+(-984#64)) else s.advancePC)=_
    split
    · exact outer_live_pc s _
    · exact outer_live_next s
  · change callerOuterLive (if !(s.mem.canRead (s.regs.read 10) 2) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · change callerOuterLive (if ConditionHolds .HI s.pstate then s.setPC (s.pc+(-104#64)) else s.advancePC)=_
    split
    · exact outer_live_pc s _
    · exact outer_live_next s
  · rfl
  · rfl
  · change callerOuterLive (if !s.pstate.z then s.setPC (s.pc+(-40#64)) else s.advancePC)=_
    split
    · exact outer_live_pc s _
    · exact outer_live_next s
  · exact outer_live_pc s (s.pc+(-120#64))
  · change callerOuterLive (if !(s.mem.canRead (s.regs.read 22+12#64) 4) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · change callerOuterLive (if ConditionHolds .LT s.pstate then s.setPC (s.pc+(-852#64)) else s.advancePC)=_
    split
    · exact outer_live_pc s _
    · exact outer_live_next s
  · change callerOuterLive (if !(s.mem.canRead (s.regs.read 29+(-56#64)) 8) then _ else _)=_
    split <;> rfl
  · change callerOuterLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+128#64) 16) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · rfl
  · rfl
  · change callerOuterLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+88#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · rfl
  · change callerOuterLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · rfl
  · rfl
  · rfl

theorem fallback_outer_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈fallbackOuterWords) :
    callerOuterLive (execWords ws s)=callerOuterLive s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change callerOuterLive (execWords ws (execWords [w] s))=_
    exact (ih (execWords [w] s) (fun v hv => h v (by simp [hv]))).trans
      (fallback_outer_word s w (h w (by simp)))

private theorem fallback_control_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈callerFallbackControlWords) :
    callerOuterLive (execWords ws s)=callerOuterLive s :=
  fallback_outer_slice s ws (fun w hw => by unfold fallbackOuterWords; simp [List.mem_append,h w hw])

private theorem min_branch_outer_live (s : State) : callerOuterLive (callerMinBranch s)=callerOuterLive s := by
  let a := execWords fallbackMinWords s
  have A := fallback_control_slice s fallbackMinWords (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
  change callerOuterLive (if a.pc=0x1028f5c then execWords [0x17ffffe2] a else a)=_
  split
  · exact (fallback_control_slice a [0x17ffffe2] (fun w h => by simp only [List.mem_singleton] at h; subst w; decide)).trans A
  · exact A

private theorem dispatch_outer_live (s : State) : callerOuterLive (callerDispatch s)=callerOuterLive s := by
  let a := execWords fallbackRangeWords s
  have A := fallback_control_slice s fallbackRangeWords (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
  change callerOuterLive (if a.pc=0x1028f50 then callerMinBranch a else a)=_
  split
  · exact (min_branch_outer_live a).trans A
  · exact A

private theorem fallback_body_outer_live (s : State) : callerOuterLive (fallbackBodyOrSkip s)=callerOuterLive s := by
  let a := callerDispatch s
  have A := dispatch_outer_live s
  change callerOuterLive (if a.pc=0x1028ee4 then execWords callerFallbackWords a else a)=_
  split
  · exact (fallback_outer_slice a callerFallbackWords (fun w hw => by unfold fallbackOuterWords; simp [List.mem_append,hw])).trans A
  · exact A

theorem fallback_loop_outer_live (s : State) (n : Nat) :
    callerOuterLive (runN fallbackStep n s)=callerOuterLive s := by
  have S (q : State) : callerOuterLive (fallbackStep q)=callerOuterLive q :=
    (fallback_control_slice (fallbackBodyOrSkip q) fallbackAdvanceWords
      (fun _ h => List.mem_of_mem_take h)).trans (fallback_body_outer_live q)
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change callerOuterLive (runN fallbackStep n (fallbackStep s))=_
    exact (ih (fallbackStep s)).trans (S s)

theorem fallback_entry_outer_live (s : State) :
    callerOuterLive (callerFallbackEntry s)=callerOuterLive s := by
  unfold callerFallbackEntry
  apply fallback_outer_slice
  intro w hw
  simp only [List.mem_append] at hw
  rcases hw with h|h
  · unfold fallbackOuterWords; simp [List.mem_append,h]
  · unfold fallbackOuterWords; simp [List.mem_append,h]

#print axioms fallback_loop_outer_live
#print axioms fallback_entry_outer_live
private theorem caller_call_simd_live (s : State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+80#64) 8=true) :
    kernelLiveSIMD (execWords callerCallWords s)=kernelLiveSIMD s := by
  let a := execWords [0x52a88f48,0x1e270101,0xaa1303e0,0xaa1703e1] s
  have L : execWords [0xf9402be8] a =
      (a.writeReg64 (.gpr 8) (a.mem.read64 (a.sp+80#64))).advancePC := by
    change (if !a.spAligned then a.setStatus (.Exception "SP alignment fault") else
      if !(a.mem.canRead (a.sp+80#64) 8) then a.setStatus (.Exception "permission fault") else
      (a.writeReg64 (.gpr 8) (a.mem.read64 (a.sp+80#64))).advancePC)=_
    have A : a.spAligned=true := ha
    have H : a.mem.canRead (a.sp+80#64) 8=true := hr
    simp only [A,H,Bool.not_true,Bool.false_eq_true,ite_false]
  have E : execWords callerCallWords s=execWords [0xf9402be8,0xd63f0100] a := by
    unfold a
    rw [show callerCallWords=[0x52a88f48,0x1e270101,0xaa1303e0,0xaa1703e1]++[0xf9402be8,0xd63f0100] by decide,exec_append]
  rw [E,exec_cons,L]
  rfl

theorem fast_caller_return_outer_live (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val) :
    callerOuterLive (fastKernelReturn width.val (execWords callerCallWords s))=callerOuterLive s := by
  let a := execWords callerCallWords s
  let t := fastKernelReturn width.val a
  have F := fast_caller_return_frame width height y src m s h hw
  have V : kernelLiveSIMD t=kernelLiveSIMD a := row64_full_caller_live a (width.val/4) (width.val%4)
  have S := caller_call_simd_live s h.aligned h.targetRead
  have G := F.2.1
  change callerOuterLive t=callerOuterLive s
  simp only [callerOuterLive,Prod.mk.injEq]
  exact ⟨F.1,G 19 (by decide) (by decide),G 20 (by decide) (by decide),G 21 (by decide) (by decide),
    G 22 (by decide) (by decide),G 23 (by decide) (by decide),G 25 (by decide) (by decide),
    G 26 (by decide) (by decide),G 27 (by decide) (by decide),G 28 (by decide) (by decide),
    G 29 (by decide) (by decide),V.trans S⟩

theorem fast_caller_row_outer_live (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val) :
    callerOuterLive (runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords s))))=callerOuterLive s := by
  let a := fastKernelReturn width.val (execWords callerCallWords s)
  let b := callerFallbackEntry a
  exact (fallback_loop_outer_live b width.val).trans ((fallback_entry_outer_live a).trans
    (fast_caller_return_outer_live width height y src m s h hw))

#print axioms fast_caller_row_outer_live
end StereoApprox.Canonical
