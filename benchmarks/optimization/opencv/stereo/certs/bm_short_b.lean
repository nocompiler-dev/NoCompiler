import BMSadLoop

namespace StereoApprox.bm_short_b
open NoCompiler

def codeL : Code := ⟨0x166fe8#64, #[0x3cef6b90#32, 0x6e3074f0#32, 0x3cef6911#32, 0x3caf6870#32, 0xad7fccb2#32, 0x2f08a614#32, 0x6e740e52#32, 0x6f08a610#32, 0x6e700e70#32, 0x0f08a633#32, 0x4f08a631#32, 0x4e732e52#32, 0x4e712e10#32, 0xad3fc0b2#32, 0x910041ef#32, 0x910080a5#32, 0xeb0701ff#32, 0x54fffded#32]⟩
def codeR : Code := ⟨0x166fe8#64, #[0x3cef6b90#32, 0x6e3074f0#32, 0x3cef6911#32, 0x3caf6870#32, 0xad7fccb2#32, 0x2e312214#32, 0x6e312210#32, 0x4e748652#32, 0x4e708670#32, 0xad3fc0b2#32, 0x910041ef#32, 0x910080a5#32, 0xeb0701ff#32, 0x54fffe6d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32]⟩

/-- The ELF clone has the same common five-instruction prefix and the verified
arithmetic slice starts at the sixth instruction. -/
theorem slice_words :
    codeL.words.toList.take 5 = codeR.words.toList.take 5 ∧
    (codeL.words.toList.drop 5).take 8 = originalArithmetic ∧
    (codeR.words.toList.drop 5).take 4 = optimizedArithmetic := by decide

/-- Both actual byte arrays start with the common prefix proved in BMSadPrefix. -/
theorem prefix_words : codeL.words.toList.take 5 = prefixB ∧
    codeR.words.toList.take 5 = prefixB := by decide

/-- Actual arithmetic window, from 0x166ffc to 0x16701c (baseline)
or 0x16700c (replacement). Both STP source vectors and FPSR agree. -/
theorem arithmetic_equiv (s : Arm64.State) (hpc : s.pc = 0x166ffc#64)
    (h : ArithmeticRanges s) :
    let l := executeWords ((codeL.words.toList.drop 5).take 8) s
    let r := executeWords ((codeR.words.toList.drop 5).take 4) s
    l.readVReg128 18 = r.readVReg128 18 ∧ l.readVReg128 16 = r.readVReg128 16 ∧
    l.fpsr = r.fpsr ∧ l.pc = 0x16701c#64 ∧ r.pc = 0x16700c#64 := by
  simp only [slice_words.2.1, slice_words.2.2]
  refine ⟨(arithmetic_outputs s h).1, (arithmetic_outputs s h).2,
    (arithmetic_flags s h).1.trans (arithmetic_flags s h).2.symm, ?_, ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide
  · change s.pc + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide

/-- Actual STP encodings immediately after the differing arithmetic. -/
theorem store_words :
    (codeL.words.toList.drop 13).take 1 = [0xad3fc0b2#32] ∧
    (codeR.words.toList.drop 9).take 1 = [0xad3fc0b2#32] := by decide

/-- Entire state agrees before STP after adjusting PC and ignoring the three
explicit scratch values. Both source vectors, FPSR, GPRs, and memory agree. -/
theorem arithmetic_frame_equiv (s : Arm64.State) (h : ArithmeticRanges s) :
    clearDead ((executeWords ((codeL.words.toList.drop 5).take 8) s).setPC 0) =
    clearDead ((executeWords ((codeR.words.toList.drop 5).take 4) s).setPC 0) := by
  rw [slice_words.2.1, slice_words.2.2]
  exact arithmetic_frame s h

/-- The full memory after the actual SAD pair store agrees. -/
theorem writeback_equiv (s : Arm64.State) (h : ArithmeticRanges s) :
    (executeWords ((codeL.words.toList.drop 13).take 1)
      (executeWords ((codeL.words.toList.drop 5).take 8) s)).mem =
    (executeWords ((codeR.words.toList.drop 9).take 1)
      (executeWords ((codeR.words.toList.drop 5).take 4) s)).mem := by
  rw [slice_words.2.1, slice_words.2.2, store_words.1, store_words.2]
  exact arithmetic_store s h _ (by decide)

/-- The actual backedge encodings and replacement padding are present. -/
theorem branch_words :
    (codeL.words.toList.drop 17) = [0x54fffded#32] ∧
    (codeR.words.toList.drop 13) = [0x54fffe6d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32] := by decide

/-- At the two branch PCs, equal flags give equal next PCs, counting padding
only on fallthrough. This proves the actual branch/exit arithmetic. -/
theorem branch_equiv (s t : Arm64.State) (hs : s.pc = 0x16702c#64)
    (ht : t.pc = 0x16701c#64) (hp : s.pstate = t.pstate) :
    (executeWords (codeL.words.toList.drop 17) s).pc = (finishBranch 0x166fe8 t).pc := by
  rw [branch_words.1]
  exact branch_b s t hs ht hp

/-- Pair store, pointer increments and compare are identical in both clones. -/
theorem tail_words :
    (codeL.words.toList.drop 13).take 4 = tailB ∧
    (codeR.words.toList.drop 9).take 4 = tailB := by decide

/-- All words in the baseline, and the replacement's live body and padding,
are accounted for by the instruction lists in the loop theorem. -/
theorem complete_words :
    codeL.words.toList = prefixB ++ originalArithmetic ++ tailB ++ [0x54fffded] ∧
    codeR.words.toList = prefixB ++ optimizedArithmetic ++ tailB ++
      [0x54fffe6d, 0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f] := by decide

def leftStep (s : Arm64.State) : Arm64.State := executeWords codeL.words.toList s

def rightStep (s : Arm64.State) : Arm64.State :=
  let t := executeWords (codeR.words.toList.take 14) s
  if t.pc = 0x166fe8 then t else executeWords (codeR.words.toList.drop 14) t

theorem leftStep_eq : leftStep = originalHeadB := by
  funext s
  simp only [leftStep, complete_words.1, execute_append, originalHeadB, originalIteration]

theorem rightStep_eq : rightStep = optimizedHeadB := by
  have hbody : codeR.words.toList.take 14 = prefixB ++ optimizedArithmetic ++ tailB ++ [0x54fffe6d] := by decide
  have hpad : codeR.words.toList.drop 14 = [0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f] := by decide
  funext s
  simp only [rightStep, hbody, hpad, optimizedHeadB, finishBranch, execute_append, optimizedArithmetic, execute_cons]

/-- Machine-code loop equivalence over these two concrete linked code arrays,
for all finite runs admitting the head data and permission invariant. -/
theorem elf_loop_equiv (n : Nat) (s t : Arm64.State) (hr : norm s = norm t) (hp : s.pc = t.pc)
    (hv : LoopValid leftStep 0x166fe8 HeadValidB n s) :
    norm (runLoop leftStep 0x166fe8 n s) = norm (runLoop rightStep 0x166fe8 n t) ∧
    (runLoop leftStep 0x166fe8 n s).pc = (runLoop rightStep 0x166fe8 n t).pc := by
  rw [leftStep_eq] at hv
  rw [leftStep_eq, rightStep_eq]
  exact loopB_equiv n s t hr hp hv

end StereoApprox.bm_short_b

#print axioms StereoApprox.bm_short_b.arithmetic_frame_equiv
#print axioms StereoApprox.bm_short_b.writeback_equiv
#print axioms StereoApprox.bm_short_b.branch_equiv
#print axioms StereoApprox.bm_short_b.elf_loop_equiv
