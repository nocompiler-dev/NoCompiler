import BMSadPrefix
import BMSadControl
namespace StereoApprox
open Arm64 NoCompiler.ISA.AArch64
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

def norm (s : Arm64.State) : Arm64.State := { s with
  pc := 0
  vregs := ⟨fun i => if i = 17 ∨ i = 19 ∨ i = 20 then 0 else s.vregs.regs i⟩ }

theorem norm_idem (s : Arm64.State) : norm (norm s) = norm s := by
  simp only [norm, State.mk.injEq, true_and, and_true]
  apply VRegFile.ext; funext i
  dsimp only; split <;> simp_all

theorem norm_frame (s : Arm64.State) (h : ArithmeticRanges s) :
    norm (executeWords originalArithmetic s) = norm (executeWords optimizedArithmetic s) := by
  have H := arithmetic_frame s h
  have hn (t : Arm64.State) : norm (clearDead (t.setPC 0)) = norm t := by
    simp only [norm, clearDead, State.setPC, State.writeVReg128, VRegFile.write, State.mk.injEq, true_and, and_true]
    apply VRegFile.ext; funext i
    dsimp only; split <;> simp_all
  exact (hn _).symm.trans ((congrArg norm H).trans (hn _))

/-- Actual pair store effect with a concrete effective address. -/
theorem stp (s : Arm64.State) (r : BitVec 5) (hr : (r == 31#5) = false) :
    exec (.stpSimd .Q128 18 16 (.Offset (.gpr r) (-16#64))) s =
      if s.mem.canWrite (s.regs.read r + (-16#64)) 16 && s.mem.canWrite (s.regs.read r + (-16#64) + 16) 16 then
        (s.setMem ((s.mem.write128 (s.regs.read r + (-16#64)) (s.readVReg128 18)).write128
          (s.regs.read r + (-16#64) + 16) (s.readVReg128 16))).advancePC
      else s.setStatus (.Exception "permission fault") := by
  change (if !(s.mem.canWrite (s.readReg64 (.gpr r) + (-16#64)) 16 && s.mem.canWrite (s.readReg64 (.gpr r) + (-16#64) + 16) 16) then
      s.setStatus (.Exception "permission fault") else
      (s.setMem ((s.mem.write128 (s.readReg64 (.gpr r) + (-16#64)) (s.readVReg128 18)).write128
        (s.readReg64 (.gpr r) + (-16#64) + 16) (s.readVReg128 16))).advancePC) = _
  simp only [State.readReg64, hr, Bool.false_eq_true, ite_false]
  cases h : (s.mem.canWrite (s.regs.read r + (-16#64)) 16 && s.mem.canWrite (s.regs.read r + (-16#64) + 16) 16) <;> simp

/-- Normalizing the scratch state commutes with the pair store. -/
theorem norm_stp (s : Arm64.State) (r : BitVec 5) (hr : (r == 31#5) = false) :
    norm (exec (.stpSimd .Q128 18 16 (.Offset (.gpr r) (-16#64))) s) =
      norm (exec (.stpSimd .Q128 18 16 (.Offset (.gpr r) (-16#64))) (norm s)) := by
  rw [stp _ _ hr, stp _ _ hr]
  have h18 : (norm s).readVReg128 18 = s.readVReg128 18 := rfl
  have h16 : (norm s).readVReg128 16 = s.readVReg128 16 := rfl
  rw [h18, h16]
  change norm (if s.mem.canWrite _ 16 && s.mem.canWrite _ 16 then _ else _) = _
  cases h : (s.mem.canWrite (s.regs.read r + (-16#64)) 16 && s.mem.canWrite (s.regs.read r + (-16#64) + 16) 16) <;>
    simp only [norm, State.readVReg128, VRegFile.read, State.setStatus, State.setMem, State.advancePC,
      h, Bool.false_eq_true, ite_true, ite_false, State.mk.injEq, true_and, and_true] <;>
    apply VRegFile.ext <;> funext i <;> dsimp only <;> split <;> simp_all

theorem norm_add (s : Arm64.State) (r : BitVec 5) (n : BitVec 12) :
    norm (exec (.addSubImm .W64 .ADD (.gpr r) (.gpr r) n false) s) =
      norm (exec (.addSubImm .W64 .ADD (.gpr r) (.gpr r) n false) (norm s)) := by
  simp only [exec, execInstWithSvc, execAddSubImm, evalAddSub]
  -- The add reads only general registers and writes one general register.
  cases hr : (r == 31#5) <;>
    simp only [norm, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, hr, Bool.false_eq_true, ite_false, ite_true, State.mk.injEq, true_and, and_true] <;>
    apply VRegFile.ext <;> funext i <;> dsimp only <;> split <;> simp_all

theorem norm_cmp (s : Arm64.State) (r i : BitVec 5) :
    norm (exec (.addSubShift .W64 .SUBS .xzr (.gpr r) (.gpr i) .LSL 0) s) =
      norm (exec (.addSubShift .W64 .SUBS .xzr (.gpr r) (.gpr i) .LSL 0) (norm s)) := by
  simp only [exec, execInstWithSvc, execAddSubShift, evalAddSub]
  simp only [norm, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState, ite_true, State.mk.injEq, true_and, and_true]
  apply VRegFile.ext; funext j; dsimp only; split <;> simp_all

def tailA : List (BitVec 32) := [0xad3fc032, 0x9100416b, 0x91008021, 0xeb06017f]
def tailB : List (BitVec 32) := [0xad3fc0b2, 0x910041ef, 0x910080a5, 0xeb0701ff]

theorem norm_tail_step (w : BitVec 32) (s : Arm64.State) (h : w ∈ tailA ++ tailB) :
    norm (executeWords [w] s) = norm (executeWords [w] (norm s)) := by
  simp [tailA, tailB] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact norm_stp s 1 (by decide)
  · exact norm_add s 11 16
  · exact norm_add s 1 32
  · exact norm_cmp s 11 6
  · exact norm_stp s 5 (by decide)
  · exact norm_add s 15 16
  · exact norm_add s 5 32
  · exact norm_cmp s 15 7

theorem execute_append (a b : List (BitVec 32)) (s : Arm64.State) :
    executeWords (a ++ b) s = executeWords b (executeWords a s) := by
  simp [executeWords, List.foldl_append]

theorem norm_tail (ws : List (BitVec 32)) (s t : Arm64.State)
    (hf : ∀ w ∈ ws, w ∈ tailA ++ tailB) (hn : norm s = norm t) :
    norm (executeWords ws s) = norm (executeWords ws t) := by
  induction ws generalizing s t with
  | nil => exact hn
  | cons w ws ih =>
    change norm (executeWords ([w] ++ ws) s) = norm (executeWords ([w] ++ ws) t)
    rw [execute_append, execute_append]
    apply ih _ _ (fun v hv => hf v (List.mem_cons_of_mem _ hv))
    rw [norm_tail_step w s (hf w (by simp)), norm_tail_step w t (hf w (by simp)), hn]

def TailPermission (s : Arm64.State) (r : BitVec 5) : Prop :=
  (s.mem.canWrite (s.regs.read r + (-16#64)) 16 &&
    s.mem.canWrite (s.regs.read r + (-16#64) + 16) 16) = true

theorem tail_permission (s t : Arm64.State) (r : BitVec 5) (h : norm s = norm t) :
    TailPermission s r ↔ TailPermission t r := by
  have hm := congrArg Arm64.State.mem h
  have hg := congrArg Arm64.State.regs h
  change s.mem = t.mem at hm
  change s.regs = t.regs at hg
  unfold TailPermission
  rw [hm, hg]

theorem pc_add (s : Arm64.State) (r : BitVec 5) (n : BitVec 12) :
    (exec (.addSubImm .W64 .ADD (.gpr r) (.gpr r) n false) s).pc = s.pc + 4#64 := by
  simp only [exec, execInstWithSvc, execAddSubImm, evalAddSub, State.writeReg, State.writeReg64, State.advancePC, Bool.false_eq_true, ite_false]

theorem pc_cmp (s : Arm64.State) (r i : BitVec 5) :
    (exec (.addSubShift .W64 .SUBS .xzr (.gpr r) (.gpr i) .LSL 0) s).pc = s.pc + 4#64 := by
  simp only [exec, execInstWithSvc, execAddSubShift, evalAddSub, State.writeReg, State.writeReg64, State.advancePC,
    State.setPState, ite_true]

theorem tailA_pc (s : Arm64.State) (h : TailPermission s 1) : (executeWords tailA s).pc = s.pc + 16#64 := by
  simp only [tailA, execute_cons]
  change (exec (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 6) .LSL 0)
    (exec (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 32 false)
      (exec (.addSubImm .W64 .ADD (.gpr 11) (.gpr 11) 16 false)
        (exec (.stpSimd .Q128 18 16 (.Offset (.gpr 1) (-16#64))) s)))).pc = _
  rw [pc_cmp, pc_add, pc_add, stp _ _ (by decide)]
  unfold TailPermission at h
  rw [BitVec.add_assoc] at h
  simp only [h, ite_true, State.advancePC, State.setMem, BitVec.add_assoc]
  rfl

theorem tailB_pc (s : Arm64.State) (h : TailPermission s 5) : (executeWords tailB s).pc = s.pc + 16#64 := by
  simp only [tailB, execute_cons]
  change (exec (.addSubShift .W64 .SUBS .xzr (.gpr 15) (.gpr 7) .LSL 0)
    (exec (.addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 32 false)
      (exec (.addSubImm .W64 .ADD (.gpr 15) (.gpr 15) 16 false)
        (exec (.stpSimd .Q128 18 16 (.Offset (.gpr 5) (-16#64))) s)))).pc = _
  rw [pc_cmp, pc_add, pc_add, stp _ _ (by decide)]
  unfold TailPermission at h
  rw [BitVec.add_assoc] at h
  simp only [h, ite_true, State.advancePC, State.setMem, BitVec.add_assoc]
  rfl

theorem norm_branch (s : Arm64.State) : norm (executeWords [0x54fffded] s) = norm s := by
  change norm (if ConditionHolds .LE s.pstate then s.setPC (s.pc + (-68#64)) else s.advancePC) = _
  cases h : ConditionHolds .LE s.pstate <;> simp only [Bool.false_eq_true, ite_false, ite_true, norm, State.setPC, State.advancePC]

theorem norm_finish (head : BitVec 64) (s : Arm64.State) : norm (finishBranch head s) = norm s := by
  have h (t : Arm64.State) : norm (executeWords [0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f] t) = norm t := by
    have nop (u : Arm64.State) : executeWords [0xd503201f] u = u.advancePC := rfl
    simp only [execute_cons, nop, norm, State.advancePC]
  have hb : norm (executeWords [0x54fffe6d] s) = norm s := by
    change norm (if ConditionHolds .LE s.pstate then s.setPC (s.pc + (-52#64)) else s.advancePC) = _
    cases h : ConditionHolds .LE s.pstate <;> simp only [Bool.false_eq_true, ite_false, ite_true, norm, State.setPC, State.advancePC]
  unfold finishBranch
  dsimp only
  split
  · exact hb
  · rw [h, hb]

/-- Execute one complete original iteration from an arithmetic-entry state. -/
def originalIteration (tail : List (BitVec 32)) (s : Arm64.State) : Arm64.State :=
  executeWords [0x54fffded] (executeWords tail (executeWords originalArithmetic s))

/-- Execute one complete replacement iteration, taking padding only on exit. -/
def optimizedIteration (head : BitVec 64) (tail : List (BitVec 32)) (s : Arm64.State) : Arm64.State :=
  finishBranch head (executeWords tail (executeWords optimizedArithmetic s))

theorem origTailPermission (s : Arm64.State) (r : BitVec 5) (h : TailPermission s r) :
    TailPermission (executeWords originalArithmetic s) r := by
  have hm := congrArg Arm64.State.mem (original_effects s)
  have hg := congrArg Arm64.State.regs (original_effects s)
  change (executeWords originalArithmetic s).mem = s.mem at hm
  change (executeWords originalArithmetic s).regs = s.regs at hg
  unfold TailPermission
  rw [hm, hg]; exact h

theorem optTailPermission (s : Arm64.State) (r : BitVec 5) (h : TailPermission s r) :
    TailPermission (executeWords optimizedArithmetic s) r := by
  have hm := congrArg Arm64.State.mem (optimized_effects s)
  have hg := congrArg Arm64.State.regs (optimized_effects s)
  change (executeWords optimizedArithmetic s).mem = s.mem at hm
  change (executeWords optimizedArithmetic s).regs = s.regs at hg
  unfold TailPermission
  rw [hm, hg]; exact h

theorem iterationA (s : Arm64.State) (h : ArithmeticRanges s) (hpc : s.pc = 0x165cdc#64)
    (hp : TailPermission s 1) :
    norm (originalIteration tailA s) = norm (optimizedIteration 0x165cc8 tailA s) ∧
    (originalIteration tailA s).pc = (optimizedIteration 0x165cc8 tailA s).pc := by
  have hn : norm (executeWords tailA (executeWords originalArithmetic s)) =
      norm (executeWords tailA (executeWords optimizedArithmetic s)) :=
    norm_tail _ _ _ (fun w hw => List.mem_append_left _ hw) (norm_frame s h)
  have origPerm : TailPermission (executeWords originalArithmetic s) 1 := by
    exact origTailPermission s _ hp
  have optPerm : TailPermission (executeWords optimizedArithmetic s) 1 := by
    exact optTailPermission s _ hp
  have hpcL : (executeWords originalArithmetic s).pc = 0x165cfc#64 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide
  have hpcR : (executeWords optimizedArithmetic s).pc = 0x165cec#64 := by
    change s.pc + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide
  have hps := congrArg Arm64.State.pstate hn
  unfold originalIteration optimizedIteration
  refine ⟨?_, ?_⟩
  · rw [norm_branch, norm_finish, hn]
  · apply branch_a
    · rw [tailA_pc _ origPerm, hpcL]; decide
    · rw [tailA_pc _ optPerm, hpcR]; decide
    · exact hps

theorem iterationB (s : Arm64.State) (h : ArithmeticRanges s) (hpc : s.pc = 0x166ffc#64)
    (hp : TailPermission s 5) :
    norm (originalIteration tailB s) = norm (optimizedIteration 0x166fe8 tailB s) ∧
    (originalIteration tailB s).pc = (optimizedIteration 0x166fe8 tailB s).pc := by
  have hn : norm (executeWords tailB (executeWords originalArithmetic s)) =
      norm (executeWords tailB (executeWords optimizedArithmetic s)) :=
    norm_tail _ _ _ (fun w hw => List.mem_append_right _ hw) (norm_frame s h)
  have origPerm : TailPermission (executeWords originalArithmetic s) 5 := by
    exact origTailPermission s _ hp
  have optPerm : TailPermission (executeWords optimizedArithmetic s) 5 := by
    exact optTailPermission s _ hp
  have hpcL : (executeWords originalArithmetic s).pc = 0x16701c#64 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide
  have hpcR : (executeWords optimizedArithmetic s).pc = 0x16700c#64 := by
    change s.pc + 4 + 4 + 4 + 4 = _
    rw [hpc]; decide
  have hps := congrArg Arm64.State.pstate hn
  unfold originalIteration optimizedIteration
  refine ⟨?_, ?_⟩
  · rw [norm_branch, norm_finish, hn]
  · apply branch_b
    · rw [tailB_pc _ origPerm, hpcL]; decide
    · rw [tailB_pc _ optPerm, hpcR]; decide
    · exact hps

def headNorm (s : Arm64.State) : Arm64.State := (norm s).setPC s.pc

theorem headNorm_eq (s t : Arm64.State) (h : norm s = norm t) (hp : s.pc = t.pc) :
    headNorm s = headNorm t := by unfold headNorm; rw [h,hp]

/-- The prefix and first widening operation overwrite every scratch register
whose value might differ at a loop backedge. -/
theorem prefix_overwrites (s : Arm64.State) (src old ring sad : BitVec 64) (p : BitVec 128) :
    (prefixResult s src old ring sad).writeVReg128 20 p =
      (prefixResult (headNorm s) src old ring sad).writeVReg128 20 p := by
  simp only [prefixResult, headNorm, norm, State.setPC, State.writeVReg128, State.readVReg128,
    VRegFile.read, VRegFile.write, State.setMem, State.mk.injEq, true_and, and_true, show ¬ ((7 : BitVec 5) = 17 ∨ (7 : BitVec 5) = 19 ∨ (7 : BitVec 5) = 20) by decide, ite_false]
  apply VRegFile.ext
  funext i
  dsimp only
  by_cases i20 : i = 20
  · simp only [i20, ite_true]
  by_cases i19 : i = 19
  · simp only [i19, ite_true]
  by_cases i18 : i = 18
  · simp only [i18, ite_true]
  by_cases i17 : i = 17
  · simp only [i17, ite_true]
  by_cases i16 : i = 16
  · simp only [i16, ite_true]
  simp only [i20, i19, i18, i17, i16, ite_false, or_false]

theorem prefixBounds_norm (s : Arm64.State) (src old ring sad : BitVec 64) :
    PrefixBounds (headNorm s) src old ring sad ↔ PrefixBounds s src old ring sad := by rfl

theorem prefixPermissions_norm (s : Arm64.State) (src old ring sad : BitVec 64) :
    PrefixPermissions (headNorm s) src old ring sad ↔ PrefixPermissions s src old ring sad := by rfl

/-- After prefix plus first optimized arithmetic word (USUBL), all initial
scratch registers have been overwritten. -/
theorem prefix_first_opt (s : Arm64.State) (src old ring sad : BitVec 64) :
    executeWords [0x2e312214] ((prefixResult s src old ring sad).setPC (s.pc + 20#64)) =
    executeWords [0x2e312214] ((prefixResult (headNorm s) src old ring sad).setPC (s.pc + 20#64)) := by
  have hv16 : (prefixResult s src old ring sad).readVReg128 16 =
    (prefixResult (headNorm s) src old ring sad).readVReg128 16 := rfl
  have hv17 : (prefixResult s src old ring sad).readVReg128 17 =
    (prefixResult (headNorm s) src old ring sad).readVReg128 17 := rfl
  rw [usubl_effect, usubl_effect]
  change (((prefixResult s src old ring sad).writeVReg128 20
      (evalSimdThreeDiff false true 0#2 2#4 0 (prefixResult s src old ring sad |>.readVReg128 16)
        (prefixResult s src old ring sad |>.readVReg128 17))).setPC (s.pc + 20#64)).advancePC =
    (((prefixResult (headNorm s) src old ring sad).writeVReg128 20
      (evalSimdThreeDiff false true 0#2 2#4 0 (prefixResult (headNorm s) src old ring sad |>.readVReg128 16)
        (prefixResult (headNorm s) src old ring sad |>.readVReg128 17))).setPC (s.pc + 20#64)).advancePC
  rw [← hv16, ← hv17, prefix_overwrites]

end StereoApprox

#print axioms StereoApprox.iterationA
#print axioms StereoApprox.iterationB
