import RowABI
import CanonicalFastRun

namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def kernelLiveSIMD (s : State) :=
  (s.readVReg128 8,s.readVReg128 9,s.readVReg128 10,s.readVReg128 11,
    s.readVReg128 12,s.readVReg128 13,s.readVReg128 14)

theorem row64_word_caller_live (s : Arm64.State) (w : BitVec 32) (hw : w∈row64Words) :
    kernelLiveSIMD ((execWords [w] s))=kernelLiveSIMD s := by
  simp only [row64Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try rfl
  · change kernelLiveSIMD ((exec (Arm64.Instr.bCond (Arm64.CondCode.LT) 0x00000000000000f0#64) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x000000000000000c#64) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0a#5) 0x0000000000000010#64)) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x10#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0b#5) 0x0000000000000010#64)) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.simdLdStMulti false true 0x2#2 3 (Arm64.Reg.gpr 0x0c#5) true 0x1f#5 0x05#5) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      SimdMemSize.ofQ,SimdMemSize.bytes,State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffa8#64) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000058#64) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.S32) 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0c#5) 0x0000000000000004#64)) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.S32) 0x04#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0a#5) 0x0000000000000004#64)) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.strSimd (Arm64.SimdMemSize.D64) 0x04#5 (Arm64.AddrMode.UnscaledOffset (Arm64.Reg.gpr 0x0b#5) 0xfffffffffffffff8#64)) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.strSimd (Arm64.SimdMemSize.S32) 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x0b#5) 0x000000000000000c#64)) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change kernelLiveSIMD ((exec (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffcc#64) s))=kernelLiveSIMD s
    simp (config := {decide := true}) [exec,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      State.writeReg64,State.writeVReg128,State.setMem,State.setStatus,State.setPC,State.advancePC,kernelLiveSIMD,State.readVReg128,VRegFile.read,VRegFile.write]
    all_goals split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A decoded slice of the measured row words preserves the caller SIMD constants. -/
theorem row64_slice_caller_live (ws : List (BitVec 32)) (s : Arm64.State)
    (h : ∀ w∈ws, w∈row64Words) : kernelLiveSIMD ((execWords ws s))=kernelLiveSIMD s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [show w::ws=[w]++ws by rfl,exec_append]
    exact (ih (execWords [w] s) (by intro v hv; exact h v (by simp [hv]))).trans
      (row64_word_caller_live s w (h w (by simp)))

private theorem row64_span_caller_live (start count : Nat) (s : Arm64.State) :
    kernelLiveSIMD ((execWords ((row64Words.drop start).take count) s))=kernelLiveSIMD s :=
  row64_slice_caller_live _ s (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))

theorem row_entry64_caller_live (g : Nat) (s : Arm64.State) : kernelLiveSIMD ((rowEntry64 g s))=kernelLiveSIMD s := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A : kernelLiveSIMD (a)=kernelLiveSIMD s := row64_span_caller_live 0 2 s
  have B : kernelLiveSIMD (b)=kernelLiveSIMD a := row64_span_caller_live 2 3 a
  have C : kernelLiveSIMD (c)=kernelLiveSIMD b := by
    change kernelLiveSIMD ((execWords [0x7100107f,0x54000062] b))=_
    rw [show [0x7100107f,0x54000062]=(row64Words.drop 5).take 2 by decide]
    exact row64_span_caller_live 5 2 b
  unfold rowEntry64
  split
  · exact (row64_span_caller_live 7 2 c).trans (C.trans (B.trans A))
  · exact (row64_span_caller_live 9 6 c).trans (C.trans (B.trans A))

theorem row_transition64_caller_live (g n : Nat) (s : Arm64.State) : kernelLiveSIMD ((rowTransition64 g n s))=kernelLiveSIMD s := by
  let q := if g=0 then s else execWords ((row64Words.drop 38).take 2) s
  have Q : kernelLiveSIMD (q)=kernelLiveSIMD s := by
    unfold q
    split
    · rfl
    · exact row64_span_caller_live 38 2 s
  change kernelLiveSIMD ((if n=0 then q else execWords tailSetup64 q))=_
  split
  · exact Q
  · exact (row64_span_caller_live 40 7 q).trans Q

theorem vector64_iteration_caller_live (s : Arm64.State) : kernelLiveSIMD ((execWords vector64Iteration s))=kernelLiveSIMD s := by
  rw [show vector64Iteration=(row64Words.drop 15).take 23 by decide]
  exact row64_span_caller_live 15 23 s

theorem scalar64_iteration_caller_live (s : Arm64.State) : kernelLiveSIMD ((execWords scalar64Iteration s))=kernelLiveSIMD s := by
  rw [show scalar64Iteration=(row64Words.drop 47).take 14 by decide]
  exact row64_span_caller_live 47 14 s

private theorem vector_loop_caller_live (s : State) (n : Nat) :
    kernelLiveSIMD (runN vectorLeft n s)=kernelLiveSIMD s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change kernelLiveSIMD (runN vectorLeft n (vectorLeft s))=_
    exact (ih (vectorLeft s)).trans (vector64_iteration_caller_live s)

private theorem scalar_loop_caller_live (s : State) (n : Nat) :
    kernelLiveSIMD (runN scalarLeft n s)=kernelLiveSIMD s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change kernelLiveSIMD (runN scalarLeft n (scalarLeft s))=_
    exact (ih (scalarLeft s)).trans (scalar64_iteration_caller_live s)

theorem row64_full_caller_live (s : State) (g n : Nat) :
    kernelLiveSIMD (execWords (row64Words.drop 61)
      (runN scalarLeft n (rowTransition64 g n (runN vectorLeft g (rowEntry64 g s)))))=kernelLiveSIMD s := by
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  let d := runN scalarLeft n c
  have A := row_entry64_caller_live g s
  have B := vector_loop_caller_live a g
  have C := row_transition64_caller_live g n b
  have D := scalar_loop_caller_live c n
  have E := row64_slice_caller_live (row64Words.drop 61) d (fun _ h => List.mem_of_mem_drop h)
  exact E.trans (D.trans (C.trans (B.trans A)))

#print axioms row64_full_caller_live
end StereoApprox.Row
