import RowSetup

namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

/-- None of the measured FP64 row symbol instructions writes SP, including
the modeled permission-fault paths. -/
theorem row64_word_sp (s : Arm64.State) (w : BitVec 32) (hw : w∈row64Words) :
    (execWords [w] s).sp=s.sp := by
  simp only [row64Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rfl
  · change (exec (Arm64.Instr.bCond (Arm64.CondCode.LT) 0x00000000000000f0#64) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x000000000000000c#64) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0a#5) 0x0000000000000010#64)) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x10#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.simdLdStMulti false true 0x2#2 3 (Arm64.Reg.gpr 0x0c#5) true 0x1f#5 0x05#5) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      SimdMemSize.ofQ,SimdMemSize.bytes,State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffa8#64) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000058#64) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.S32) 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0c#5) 0x0000000000000004#64)) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.S32) 0x04#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0a#5) 0x0000000000000004#64)) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.strSimd (Arm64.SimdMemSize.D64) 0x04#5 (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x0b#5) 0xfffffffffffffff8#64)) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.strSimd (Arm64.SimdMemSize.S32) 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0b#5) 0x000000000000000c#64)) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl
  · change (exec (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffcc#64) s).sp=s.sp
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC]
    split <;> rfl

/-- A decoded slice made exclusively of the measured row words preserves SP. -/
theorem row64_slice_sp (ws : List (BitVec 32)) (s : Arm64.State)
    (h : ∀ w∈ws, w∈row64Words) : (execWords ws s).sp=s.sp := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [show w::ws=[w]++ws by rfl,exec_append]
    exact (ih (execWords [w] s) (by intro v hv; exact h v (by simp [hv]))).trans
      (row64_word_sp s w (h w (by simp)))

private theorem row64_span_sp (start count : Nat) (s : Arm64.State) :
    (execWords ((row64Words.drop start).take count) s).sp=s.sp :=
  row64_slice_sp _ s (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))

theorem row_entry64_sp (g : Nat) (s : Arm64.State) : (rowEntry64 g s).sp=s.sp := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A : a.sp=s.sp := row64_span_sp 0 2 s
  have B : b.sp=a.sp := row64_span_sp 2 3 a
  have C : c.sp=b.sp := by
    change (execWords [0x7100107f,0x54000062] b).sp=_
    rw [show [0x7100107f,0x54000062]=(row64Words.drop 5).take 2 by decide]
    exact row64_span_sp 5 2 b
  unfold rowEntry64
  split
  · exact (row64_span_sp 7 2 c).trans (C.trans (B.trans A))
  · exact (row64_span_sp 9 6 c).trans (C.trans (B.trans A))

theorem row_transition64_sp (g n : Nat) (s : Arm64.State) : (rowTransition64 g n s).sp=s.sp := by
  let q := if g=0 then s else execWords ((row64Words.drop 38).take 2) s
  have Q : q.sp=s.sp := by
    unfold q
    split
    · rfl
    · exact row64_span_sp 38 2 s
  change (if n=0 then q else execWords tailSetup64 q).sp=_
  split
  · exact Q
  · exact (row64_span_sp 40 7 q).trans Q

theorem vector64_iteration_sp (s : Arm64.State) : (execWords vector64Iteration s).sp=s.sp := by
  rw [show vector64Iteration=(row64Words.drop 15).take 23 by decide]
  exact row64_span_sp 15 23 s

theorem scalar64_iteration_sp (s : Arm64.State) : (execWords scalar64Iteration s).sp=s.sp := by
  rw [show scalar64Iteration=(row64Words.drop 47).take 14 by decide]
  exact row64_span_sp 47 14 s

private theorem branch_simd_frame (s : Arm64.State) (cond : CondCode) (off : BitVec 64) (r : BitVec 5) :
    (exec (.bCond cond off) s).readVReg128 r=s.readVReg128 r := by
  change State.readVReg128 (if ConditionHolds cond s.pstate then s.setPC (s.pc+off) else s.advancePC) r=_
  split <;> rfl

private theorem row_guard_fallback_live (s : Arm64.State) (r : BitVec 5) :
    (execWords (row64Words.take 2) s).readVReg128 r=s.readVReg128 r := by
  change (exec (.bCond .LT 240) (execWords [0x7100047f] s)).readVReg128 r=_
  exact (branch_simd_frame _ .LT 240 r).trans (by rfl)

private theorem row_four_fallback_live (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x7100107f,0x54000062] s).readVReg128 r=s.readVReg128 r := by
  change (exec (.bCond .CS 12) (execWords [0x7100107f] s)).readVReg128 r=_
  exact (branch_simd_frame _ .CS 12 r).trans (by rfl)

theorem row_entry64_fallback_live (g : Nat) (s : Arm64.State) (r : BitVec 5)
    (hr : r=13 ∨ r=14) : (rowEntry64 g s).readVReg128 r=s.readVReg128 r := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A : a.readVReg128 r=s.readVReg128 r := row_guard_fallback_live s r
  have B : b.readVReg128 r=a.readVReg128 r := by rcases hr with rfl|rfl <;> rfl
  have C := row_four_fallback_live b r
  unfold rowEntry64
  split
  · change c.readVReg128 r=_
    exact C.trans (B.trans A)
  · have D : (execWords vectorSetup64 c).readVReg128 r=c.readVReg128 r := by
      rcases hr with rfl|rfl <;> rfl
    exact D.trans (C.trans (B.trans A))

theorem row_transition64_fallback_live (g n : Nat) (s : Arm64.State) (r : BitVec 5)
    (hr : r=13 ∨ r=14) : (rowTransition64 g n s).readVReg128 r=s.readVReg128 r := by
  let q := if g=0 then s else execWords ((row64Words.drop 38).take 2) s
  have Q : q.readVReg128 r=s.readVReg128 r := by
    unfold q
    split
    · rfl
    · change (exec (.bCond .EQ 88) (execWords [0xeb08013f] s)).readVReg128 r=_
      exact (branch_simd_frame _ .EQ 88 r).trans (by rfl)
  change (if n=0 then q else execWords tailSetup64 q).readVReg128 r=_
  split
  · exact Q
  · have H : (execWords tailSetup64 q).readVReg128 r=q.readVReg128 r := by
      rcases hr with rfl|rfl <;> rfl
    exact H.trans Q

private theorem branch_status_frame (s : Arm64.State) (cond : CondCode) (off : BitVec 64) :
    (exec (.bCond cond off) s).status=s.status := by
  change (if ConditionHolds cond s.pstate then s.setPC (s.pc+off) else s.advancePC).status=_
  split <;> rfl

/-- The decoded positive-width kernel entry and its transition contain no
faulting memory accesses and preserve execution status. -/
theorem row_entry64_status (g : Nat) (s : Arm64.State) : (rowEntry64 g s).status=s.status := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A : a.status=s.status := by
    change (exec (.bCond .LT 240) (execWords [0x7100047f] s)).status=_
    exact (branch_status_frame _ .LT 240).trans (by rfl)
  have B : b.status=a.status := rfl
  have C : c.status=b.status := by
    change (exec (.bCond .CS 12) (execWords [0x7100107f] b)).status=_
    exact (branch_status_frame _ .CS 12).trans (by rfl)
  have S (q : Arm64.State) : (execWords ((row64Words.drop 7).take 2) q).status=q.status := rfl
  have V (q : Arm64.State) : (execWords vectorSetup64 q).status=q.status := rfl
  unfold rowEntry64
  split
  · exact (S c).trans (C.trans (B.trans A))
  · exact (V c).trans (C.trans (B.trans A))

theorem row_transition64_status (g n : Nat) (s : Arm64.State) : (rowTransition64 g n s).status=s.status := by
  let q := if g=0 then s else execWords ((row64Words.drop 38).take 2) s
  have Q : q.status=s.status := by
    unfold q
    split
    · rfl
    · change (exec (.bCond .EQ 88) (execWords [0xeb08013f] s)).status=_
      exact (branch_status_frame _ .EQ 88).trans (by rfl)
  have T (a : Arm64.State) : (execWords tailSetup64 a).status=a.status := rfl
  change (if n=0 then q else execWords tailSetup64 q).status=_
  split
  · exact Q
  · exact (T q).trans Q

end StereoApprox.Row
