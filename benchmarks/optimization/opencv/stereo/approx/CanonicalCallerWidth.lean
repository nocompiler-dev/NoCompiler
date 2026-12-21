import CanonicalCallerSuffix
import CanonicalCallerLoop
import RowCallerLive

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def widthReg (s : State) := s.regs.read 3
private theorem width_reg_pc (s : State) (p : BitVec 64) :
    widthReg (s.setPC p)=widthReg s := rfl
private theorem width_reg_next (s : State) :
    widthReg s.advancePC=widthReg s := rfl

def fallbackWidthWords := callerFallbackWords ++ callerFallbackControlWords ++ callerFallbackSetupWords

private theorem fallback_width_word (s : State) (w : BitVec 32) (hw : w∈fallbackWidthWords) :
    widthReg (execWords [w] s)=widthReg s := by
  rw [show fallbackWidthWords=[0x12003d8c, 0x13003d8c, 0x1e620182, 0x1e6d0843, 0xbd400164, 0x1e22c084, 0x6e180424, 0x1e6319c3, 0x4fc39084, 0x0e616884, 0x9e6702a5, 0x1e650863, 0x1e624063, 0x1e622000, 0x91000718, 0xfc1f8124, 0x1e270322, 0x1e230c42, 0xbd000122, 0x91003129, 0x9100116b, 0xf1000508, 0x54ffe140, 0x78c0254c, 0x5100418d, 0x713fc1bf, 0x54fffcc8, 0x1e630182, 0x1e622000, 0x54fffec1, 0x17ffffe2, 0x7100047f, 0x54ffe56b, 0xfc5c83a0, 0x3dc023e1, 0x1e22c021, 0x2a0303e8, 0xf9402fe9, 0x91002129, 0xa9472beb, 0x9b1c296a, 0xaa1303eb, 0x14000018] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w
  · rfl
  · rfl
  · rfl
  · rfl
  · change widthReg (if !(s.mem.canRead (s.regs.read 11+0#64) 4) then _ else _)=_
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
  · change widthReg (if !(s.mem.canWrite (s.regs.read 9+(-8#64)) 8) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · change widthReg (if !(s.mem.canWrite (s.regs.read 9+0#64) 4) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · rfl
  · change widthReg (if s.pstate.z then s.setPC (s.pc+(-984#64)) else s.advancePC)=_
    split
    · exact width_reg_pc s _
    · exact width_reg_next s
  · change widthReg (if !(s.mem.canRead (s.regs.read 10) 2) then _ else _)=_
    split <;> rfl
  · rfl
  · rfl
  · change widthReg (if ConditionHolds .HI s.pstate then s.setPC (s.pc+(-104#64)) else s.advancePC)=_
    split
    · exact width_reg_pc s _
    · exact width_reg_next s
  · rfl
  · rfl
  · change widthReg (if !s.pstate.z then s.setPC (s.pc+(-40#64)) else s.advancePC)=_
    split
    · exact width_reg_pc s _
    · exact width_reg_next s
  · exact width_reg_pc s (s.pc+(-120#64))
  · rfl
  · change widthReg (if ConditionHolds .LT s.pstate then s.setPC (s.pc+(-852#64)) else s.advancePC)=_
    split
    · exact width_reg_pc s _
    · exact width_reg_next s
  · change widthReg (if !(s.mem.canRead (s.regs.read 29+(-56#64)) 8) then _ else _)=_
    split <;> rfl
  · change widthReg (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+128#64) 16) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · rfl
  · rfl
  · change widthReg (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+88#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · rfl
  · change widthReg (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · rfl
  · rfl
  · rfl

theorem fallback_width_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈fallbackWidthWords) :
    widthReg (execWords ws s)=widthReg s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change widthReg (execWords ws (execWords [w] s))=_
    exact (ih (execWords [w] s) (fun v hv => h v (by simp [hv]))).trans
      (fallback_width_word s w (h w (by simp)))

private theorem fallback_width_control_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈callerFallbackControlWords) :
    widthReg (execWords ws s)=widthReg s :=
  fallback_width_slice s ws (fun w hw => by unfold fallbackWidthWords; simp [List.mem_append,h w hw])

private theorem min_branch_width (s : State) : widthReg (callerMinBranch s)=widthReg s := by
  let a := execWords fallbackMinWords s
  have A := fallback_width_control_slice s fallbackMinWords (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
  change widthReg (if a.pc=0x1028f5c then execWords [0x17ffffe2] a else a)=_
  split
  · exact (fallback_width_control_slice a [0x17ffffe2] (fun w h => by simp only [List.mem_singleton] at h; subst w; decide)).trans A
  · exact A

private theorem dispatch_width (s : State) : widthReg (callerDispatch s)=widthReg s := by
  let a := execWords fallbackRangeWords s
  have A := fallback_width_control_slice s fallbackRangeWords (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))
  change widthReg (if a.pc=0x1028f50 then callerMinBranch a else a)=_
  split
  · exact (min_branch_width a).trans A
  · exact A

private theorem fallback_body_width (s : State) : widthReg (fallbackBodyOrSkip s)=widthReg s := by
  let a := callerDispatch s
  have A := dispatch_width s
  change widthReg (if a.pc=0x1028ee4 then execWords callerFallbackWords a else a)=_
  split
  · exact (fallback_width_slice a callerFallbackWords (fun w hw => by unfold fallbackWidthWords; simp [List.mem_append,hw])).trans A
  · exact A

theorem fallback_loop_width (s : State) (n : Nat) :
    widthReg (runN fallbackStep n s)=widthReg s := by
  have S (q : State) : widthReg (fallbackStep q)=widthReg q :=
    (fallback_width_control_slice (fallbackBodyOrSkip q) fallbackAdvanceWords
      (fun _ h => List.mem_of_mem_take h)).trans (fallback_body_width q)
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change widthReg (runN fallbackStep n (fallbackStep s))=_
    exact (ih (fallbackStep s)).trans (S s)


/-- The fallback suffix retains the Mat width reloaded at the kernel return. -/
theorem fallback_suffix_width (s : State) (n : Nat)
    (pc : s.pc=0x1028d40#64)
    (hr : s.mem.canRead (s.regs.read 22+12#64) 4=true) :
    (runN fallbackStep n (callerFallbackEntry s)).regs.read 3 =
      (s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64 := by
  have L := fallback_loop_width (callerFallbackEntry s) n
  change (runN fallbackStep n (callerFallbackEntry s)).regs.read 3 =
    (callerFallbackEntry s).regs.read 3 at L
  rw [L]
  unfold callerFallbackEntry
  rw [exec_append]
  have S := fallback_width_slice (execWords callerReturnWords s) callerFallbackSetupWords
    (fun w h => by unfold fallbackWidthWords; simp [List.mem_append,h])
  change (execWords callerFallbackSetupWords (execWords callerReturnWords s)).regs.read 3 =
    (execWords callerReturnWords s).regs.read 3 at S
  rw [S]
  exact (caller_return_width s pc hr).2.1

#print axioms fallback_suffix_width
end StereoApprox.Canonical
