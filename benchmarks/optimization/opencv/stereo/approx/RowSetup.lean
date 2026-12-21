import RowELF

namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem mov64 (a : BitVec 64) : 0#64 ||| shiftVal .W64 a .LSL 0 = a := by simp [shiftVal, shift64]

def vectorSetup64 := (row64Words.drop 9).take 6
def vectorSetup32 := (row32Words.drop 7).take 6
def tailSetup64 := (row64Words.drop 40).take 7
def tailSetup32 := (row32Words.drop 24).take 7

/-- The straight-line vector setup copies the ABI output base and rounds the
zero-extended count down to a multiple of four. -/
theorem vector_setup64 (s : Arm64.State) :
    let t := execWords vectorSetup64 s
    t.mem = s.mem ∧ t.regs.read 12 = s.regs.read 2 ∧
    t.regs.read 13 = (s.regs.read 8 &&& 0x7ffffffc) ∧
    t.regs.read 10 = s.regs.read 1 ∧ t.regs.read 11 = s.regs.read 0 ∧
    t.readVReg128 2 = 0x3ff00000000000003ff0000000000000 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · change 0#64 ||| shiftVal .W64 (s.regs.read 2) .LSL 0 = _; exact mov64 _
  · change 0#64 ||| shiftVal .W64 (s.regs.read 8 &&& 0x7ffffffc) .LSL 0 = _; exact mov64 _
  · change 0#64 ||| shiftVal .W64 (s.regs.read 1) .LSL 0 = _; exact mov64 _
  · change 0#64 ||| shiftVal .W64 (s.regs.read 0) .LSL 0 = _; exact mov64 _

theorem vector_setup32 (s : Arm64.State) :
    let t := execWords vectorSetup32 s
    t.mem = s.mem ∧ t.regs.read 12 = s.regs.read 2 ∧
    t.regs.read 13 = (s.regs.read 9 &&& 0x7ffffffc) ∧
    t.regs.read 10 = s.regs.read 1 ∧ t.regs.read 11 = s.regs.read 0 ∧
    t.readVReg128 2 = 0x3f8000003f8000003f8000003f800000 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · change 0#64 ||| shiftVal .W64 (s.regs.read 2) .LSL 0 = _; exact mov64 _
  · change 0#64 ||| shiftVal .W64 (s.regs.read 9 &&& 0x7ffffffc) .LSL 0 = _; exact mov64 _
  · change 0#64 ||| shiftVal .W64 (s.regs.read 1) .LSL 0 = _; exact mov64 _
  · change 0#64 ||| shiftVal .W64 (s.regs.read 0) .LSL 0 = _; exact mov64 _

/-- No input/output memory access occurs in either measured tail setup. -/
theorem tail_setup64_mem (s : Arm64.State) : (execWords tailSetup64 s).mem = s.mem := rfl
theorem tail_setup32_mem (s : Arm64.State) : (execWords tailSetup32 s).mem = s.mem := rfl

private theorem add64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a+b := by
  change ((0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).truncate 64) = _
  bv_decide
private theorem sub64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a-b := by
  change ((1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64) = _
  bv_decide

theorem tail_setup64 (s : Arm64.State) :
    let t := execWords tailSetup64 s
    t.regs.read 11 = s.regs.read 2 + ((s.regs.read 9).truncate 32).zeroExtend 64 * 12 + 8 ∧
    t.regs.read 10 = s.regs.read 0 + (s.regs.read 9 <<< 2) ∧
    t.regs.read 12 = s.regs.read 1 + (s.regs.read 9 <<< 2) ∧
    t.regs.read 8 = s.regs.read 8 - s.regs.read 9 ∧ t.readVReg64 2 = 0x3ff0000000000000 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change (AddWithCarry64 (s.regs.read 2 + ((s.regs.read 9).truncate 32).zeroExtend 64 * 12) 8 false).1 = _
    exact add64 _ _
  · change (AddWithCarry64 (s.regs.read 0) (shiftVal .W64 (s.regs.read 9) .LSL 2) false).1 = _
    rw [add64]; rfl
  · change (AddWithCarry64 (s.regs.read 1) (shiftVal .W64 (s.regs.read 9) .LSL 2) false).1 = _
    rw [add64]; rfl
  · change (AddWithCarry64 (s.regs.read 8) (~~~shiftVal .W64 (s.regs.read 9) .LSL 0) true).1 = _
    rw [sub64]; simp [shiftVal, shift64]

theorem tail_setup32 (s : Arm64.State) :
    let t := execWords tailSetup32 s
    t.regs.read 11 = s.regs.read 2 + ((s.regs.read 8).truncate 32).zeroExtend 64 * 12 + 8 ∧
    t.regs.read 8 = s.regs.read 0 + (s.regs.read 8 <<< 2) ∧
    t.regs.read 10 = s.regs.read 1 + (s.regs.read 8 <<< 2) ∧
    t.regs.read 9 = s.regs.read 9 - s.regs.read 8 ∧ t.readVReg32 2 = 0x3f800000 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change (AddWithCarry64 (s.regs.read 2 + ((s.regs.read 8).truncate 32).zeroExtend 64 * 12) 8 false).1 = _
    exact add64 _ _
  · change (AddWithCarry64 (s.regs.read 0) (shiftVal .W64 (s.regs.read 8) .LSL 2) false).1 = _
    rw [add64]; rfl
  · change (AddWithCarry64 (s.regs.read 1) (shiftVal .W64 (s.regs.read 8) .LSL 2) false).1 = _
    rw [add64]; rfl
  · change (AddWithCarry64 (s.regs.read 9) (~~~shiftVal .W64 (s.regs.read 8) .LSL 0) true).1 = _
    rw [sub64]; simp [shiftVal, shift64]

/-- The signed count guard is a direct property of CMP's architectural flags. -/
theorem cmp_one_lt (n : BitVec 32) :
    ConditionHolds .LT (AddWithCarry32 n (~~~1#32) true).2 = n.slt 1#32 := by
  change (((1#33 + ((~~~1#32).zeroExtend 33 + n.zeroExtend 33)).truncate 32).msb !=
    ((1#33 + ((~~~1#32).signExtend 33 + n.signExtend 33)).msb !=
      ((1#33 + ((~~~1#32).zeroExtend 33 + n.zeroExtend 33)).truncate 32).msb)) = _
  bv_decide

private theorem cmp_effect (s : Arm64.State) :
    execWords [0x7100047f] s = (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC := by
  change exec (.addSubImm .W32 .SUBS .xzr (.gpr 3) 1 false) s = _
  simp only [exec, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.readReg32, State.writeReg, State.writeReg64]
  simp (config := {decide := true})

private theorem guard_branch (s : Arm64.State) (offset : BitVec 64) :
    exec (.bCond .LT offset) ((s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC) =
      if (s.regs.read 3).truncate 32 |>.slt 1#32 then
        ((s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC).setPC (s.pc+4#64+offset)
      else ((s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC).advancePC := by
  change (if ConditionHolds .LT (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2 then _ else _) = _
  rw [cmp_one_lt]
  rfl

theorem entry_guard64 (s : Arm64.State) :
    let t := execWords (row64Words.take 2) s
    t.pc = (if (s.regs.read 3).truncate 32 |>.slt 1#32 then s.pc+244#64 else s.pc+8#64) ∧ t.mem = s.mem := by
  dsimp only
  change (execWords [0x7100047f, 0x5400078b] s).pc = _ ∧ (execWords [0x7100047f, 0x5400078b] s).mem = _
  rw [exec_cons, cmp_effect]
  let t := (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  change (exec (.bCond .LT 240) t).pc = _ ∧ (exec (.bCond .LT 240) t).mem = _
  rw [guard_branch]
  split
  · constructor
    · change s.pc+4#64+240#64 = s.pc+244#64
      rw [BitVec.add_assoc]; rfl
    · rfl
  · constructor
    · change s.pc+4#64+4#64 = s.pc+8#64
      rw [BitVec.add_assoc]; rfl
    · rfl

theorem entry_guard32 (s : Arm64.State) :
    let t := execWords (row32Words.take 2) s
    t.pc = (if (s.regs.read 3).truncate 32 |>.slt 1#32 then s.pc+164#64 else s.pc+8#64) ∧ t.mem = s.mem := by
  dsimp only
  change (execWords [0x7100047f, 0x5400050b] s).pc = _ ∧ (execWords [0x7100047f, 0x5400050b] s).mem = _
  rw [exec_cons, cmp_effect]
  let t := (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  change (exec (.bCond .LT 160) t).pc = _ ∧ (exec (.bCond .LT 160) t).mem = _
  rw [guard_branch]
  split
  · constructor
    · change s.pc+4#64+160#64 = s.pc+164#64
      rw [BitVec.add_assoc]; rfl
    · rfl
  · constructor
    · change s.pc+4#64+4#64 = s.pc+8#64
      rw [BitVec.add_assoc]; rfl
    · rfl

theorem vector_setup64_pc (s : Arm64.State) : (execWords vectorSetup64 s).pc = s.pc + 24#64 := by
  change s.pc+4#64+4#64+4#64+4#64+4#64+4#64 = _
  bv_omega

theorem vector_setup32_pc (s : Arm64.State) : (execWords vectorSetup32 s).pc = s.pc + 24#64 := by
  change s.pc+4#64+4#64+4#64+4#64+4#64+4#64 = _
  bv_omega

theorem tail_setup64_pc (s : Arm64.State) : (execWords tailSetup64 s).pc = s.pc + 28#64 := by
  change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64 = _
  bv_omega

theorem tail_setup32_pc (s : Arm64.State) : (execWords tailSetup32 s).pc = s.pc + 28#64 := by
  change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64 = _
  bv_omega

/-- Zero or negative signed count reaches RET directly without modifying memory. -/
theorem empty64 (s : Arm64.State) (hp : s.pc = 0x10590#64)
    (hn : ((s.regs.read 3).truncate 32).slt 1#32 = true) :
    (execWords (row64Words.take 2) s).pc = 0x10684#64 ∧
    (execWords (row64Words.take 2) s).mem = s.mem := by
  have H := entry_guard64 s
  rw [hn, ite_eq_left rfl, hp] at H
  exact H

theorem empty32 (s : Arm64.State) (hp : s.pc = 0x10690#64)
    (hn : ((s.regs.read 3).truncate 32).slt 1#32 = true) :
    (execWords (row32Words.take 2) s).pc = 0x10734#64 ∧
    (execWords (row32Words.take 2) s).mem = s.mem := by
  have H := entry_guard32 s
  rw [hn, ite_eq_left rfl, hp] at H
  exact H

private theorem cmp64_zero (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub64]
  bv_decide

private theorem cmp64_effect (s : Arm64.State) (a b : BitVec 5)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) :
    exec (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.regs.read a) (~~~s.regs.read b) true).2).advancePC := by
  simp only [exec, execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.readReg64, ha, hb,
    State.writeReg, State.writeReg64, Bool.false_eq_true, ite_false, ite_true, shiftVal, shift64]
  simp

private theorem exit_branch (s : Arm64.State) (a b : BitVec 5) (offset : BitVec 64)
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) :
    exec (.bCond .EQ offset) (exec (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s) =
      let t := (s.setPState (AddWithCarry64 (s.regs.read a) (~~~s.regs.read b) true).2).advancePC
      if s.regs.read a = s.regs.read b then t.setPC (s.pc+4#64+offset) else t.advancePC := by
  rw [cmp64_effect s a b ha hb]
  change (if (AddWithCarry64 (s.regs.read a) (~~~s.regs.read b) true).2.z then _ else _) = _
  rw [cmp64_zero]
  simp only [beq_iff_eq]
  rfl

/-- Post-vector CMP/B.EQ skips the scalar tail precisely when no pixels remain. -/
theorem vector_exit64 (s : Arm64.State) :
    let t := execWords ((row64Words.drop 38).take 2) s
    t.pc = (if s.regs.read 9 = s.regs.read 8 then s.pc+92#64 else s.pc+8#64) ∧ t.mem = s.mem := by
  dsimp only
  change (execWords [0xeb08013f, 0x540002c0] s).pc = _ ∧ (execWords [0xeb08013f, 0x540002c0] s).mem = _
  change (exec (.bCond .EQ 88) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 8) .LSL 0) s)).pc = _ ∧
    (exec (.bCond .EQ 88) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 8) .LSL 0) s)).mem = _
  rw [exit_branch _ _ _ _ (by decide) (by decide)]
  split
  · constructor
    · change s.pc+4#64+88#64 = s.pc+92#64; rw [BitVec.add_assoc]; rfl
    · rfl
  · constructor
    · change s.pc+4#64+4#64 = s.pc+8#64; rw [BitVec.add_assoc]; rfl
    · rfl

theorem vector_exit32 (s : Arm64.State) :
    let t := execWords ((row32Words.drop 22).take 2) s
    t.pc = (if s.regs.read 8 = s.regs.read 9 then s.pc+76#64 else s.pc+8#64) ∧ t.mem = s.mem := by
  dsimp only
  change (execWords [0xeb09011f, 0x54000240] s).pc = _ ∧ (execWords [0xeb09011f, 0x54000240] s).mem = _
  change (exec (.bCond .EQ 72) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0) s)).pc = _ ∧
    (exec (.bCond .EQ 72) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0) s)).mem = _
  rw [exit_branch _ _ _ _ (by decide) (by decide)]
  split
  · constructor
    · change s.pc+4#64+72#64 = s.pc+76#64; rw [BitVec.add_assoc]; rfl
    · rfl
  · constructor
    · change s.pc+4#64+4#64 = s.pc+8#64; rw [BitVec.add_assoc]; rfl
    · rfl

def widenPrefix64 := (row64Words.drop 2).take 3
def countPrefix32 := (row32Words.drop 2).take 1

theorem prefix64 (s : Arm64.State) :
    let t := execWords widenPrefix64 s
    t.mem = s.mem ∧ t.regs.read 8 = ((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    t.readVReg64 0 = evalFpCvt32To64 (s.readVReg32 0) ∧
    t.readVReg64 1 = evalFpCvt32To64 (s.readVReg32 1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (( (0#64 ||| shiftVal .W32 (((s.regs.read 3).truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64 |>.truncate 32 |>.zeroExtend 64) = _
    simp [shiftVal, shift32]
  · change ((evalFpCvt32To64 (s.readVReg32 0)).zeroExtend 128).truncate 64 = _
    simp
  · change ((evalFpCvt32To64 (s.readVReg32 1)).zeroExtend 128).truncate 64 = _
    simp

theorem prefix32 (s : Arm64.State) :
    let t := execWords countPrefix32 s
    t.mem = s.mem ∧ t.regs.read 9 = ((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    t.readVReg32 0 = s.readVReg32 0 ∧ t.readVReg32 1 = s.readVReg32 1 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  change (( (0#64 ||| shiftVal .W32 (((s.regs.read 3).truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64 |>.truncate 32 |>.zeroExtend 64) = _
  simp [shiftVal, shift32]

theorem vector_exit64_regs (s : Arm64.State) :
    (execWords ((row64Words.drop 38).take 2) s).regs = s.regs := by
  change (exec (.bCond .EQ 88) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 8) .LSL 0) s)).regs = _
  rw [exit_branch _ _ _ _ (by decide) (by decide)]; split <;> rfl

theorem vector_exit32_regs (s : Arm64.State) :
    (execWords ((row32Words.drop 22).take 2) s).regs = s.regs := by
  change (exec (.bCond .EQ 72) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0) s)).regs = _
  rw [exit_branch _ _ _ _ (by decide) (by decide)]; split <;> rfl

/-- For positive remainder, execute the actual post-vector branch and tail setup;
for zero remainder execute only the branch to RET. A short row has already
skipped the vector setup and enters the scalar setup directly. -/
def rowTransition64 (groups tail : Nat) (s : Arm64.State) : Arm64.State :=
  let q := if groups = 0 then s else execWords ((row64Words.drop 38).take 2) s
  if tail = 0 then q else execWords tailSetup64 q

def rowTransition32 (groups tail : Nat) (s : Arm64.State) : Arm64.State :=
  let q := if groups = 0 then s else execWords ((row32Words.drop 22).take 2) s
  if tail = 0 then q else execWords tailSetup32 q

theorem transition64_mem (g t : Nat) (s : Arm64.State) :
    (rowTransition64 g t s).mem = s.mem := by
  unfold rowTransition64
  split <;> split <;> first | rfl | exact (vector_exit64 s).2

theorem transition32_mem (g t : Nat) (s : Arm64.State) :
    (rowTransition32 g t s).mem = s.mem := by
  unfold rowTransition32
  split <;> split <;> first | rfl | exact (vector_exit32 s).2

theorem cmp_four_ge (n : BitVec 32) :
    ConditionHolds .CS (AddWithCarry32 n (~~~4#32) true).2 = (4#32).ule n := by
  change (1#33 + ((~~~4#32).zeroExtend 33 + n.zeroExtend 33)).msb = _
  bv_decide

private theorem cmp_four_effect (s : Arm64.State) :
    execWords [0x7100107f] s = (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC := by
  change exec (.addSubImm .W32 .SUBS .xzr (.gpr 3) 4 false) s = _
  simp only [exec, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.readReg32, State.writeReg, State.writeReg64]
  simp (config := {decide := true})

theorem dispatch_four (s : Arm64.State) :
    let t := execWords [0x7100107f,0x54000062] s
    t.pc = (if (4#32).ule ((s.regs.read 3).truncate 32) then s.pc+16#64 else s.pc+8#64) ∧ t.mem = s.mem := by
  dsimp only
  rw [exec_cons,cmp_four_effect]
  let q := (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC
  have h : execWords [0x54000062] q =
      if (4#32).ule ((s.regs.read 3).truncate 32) then q.setPC (s.pc+4#64+12#64) else q.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~4#32) true).2 then _ else _) = _
    rw [cmp_four_ge]; rfl
  change (execWords [0x54000062] q).pc = _ ∧ (execWords [0x54000062] q).mem = _
  rw [h]
  split
  · constructor
    · change s.pc+4#64+12#64 = s.pc+16#64; rw [BitVec.add_assoc]; rfl
    · rfl
  · constructor
    · change s.pc+4#64+4#64 = s.pc+8#64; rw [BitVec.add_assoc]; rfl
    · rfl

/-- The two short-row paths set the vector prefix size to zero and jump to
scalar setup without touching memory. -/
theorem short_setup64 (s : Arm64.State) :
    let t := execWords ((row64Words.drop 7).take 2) s
    t.regs.read 9 = 0 ∧ t.pc = s.pc+132#64 ∧ t.mem = s.mem := by
  refine ⟨?_, ?_, rfl⟩
  · change 0#64 ||| shiftVal .W64 0 .LSL 0 = _; exact mov64 _
  · change s.pc+4#64+128#64 = _; rw [BitVec.add_assoc]; rfl

theorem short_setup32 (s : Arm64.State) :
    let t := execWords ((row32Words.drop 5).take 2) s
    t.regs.read 8 = 0 ∧ t.pc = s.pc+76#64 ∧ t.mem = s.mem := by
  refine ⟨?_, ?_, rfl⟩
  · change 0#64 ||| shiftVal .W64 0 .LSL 0 = _; exact mov64 _
  · change s.pc+4#64+72#64 = _; rw [BitVec.add_assoc]; rfl

/-- Measured positive-count entry path. The signed nonpositive guard is proved
separately because it directly reaches RET. -/
def rowEntry64 (g : Nat) (s : Arm64.State) : Arm64.State :=
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  if g = 0 then execWords ((row64Words.drop 7).take 2) c else execWords vectorSetup64 c

def rowEntry32 (g : Nat) (s : Arm64.State) : Arm64.State :=
  let a := execWords (row32Words.take 2) s
  let b := execWords countPrefix32 a
  let c := execWords [0x7100107f,0x54000062] b
  if g = 0 then execWords ((row32Words.drop 5).take 2) c else execWords vectorSetup32 c

theorem row_entry64_mem (g : Nat) (s : Arm64.State) : (rowEntry64 g s).mem = s.mem := by
  unfold rowEntry64
  split
  · rw [(short_setup64 _).2.2,(dispatch_four _).2,(prefix64 _).1,(entry_guard64 _).2]
  · rw [(vector_setup64 _).1,(dispatch_four _).2,(prefix64 _).1,(entry_guard64 _).2]

theorem row_entry32_mem (g : Nat) (s : Arm64.State) : (rowEntry32 g s).mem = s.mem := by
  unfold rowEntry32
  split
  · rw [(short_setup32 _).2.2,(dispatch_four _).2,(prefix32 _).1,(entry_guard32 _).2]
  · rw [(vector_setup32 _).1,(dispatch_four _).2,(prefix32 _).1,(entry_guard32 _).2]

theorem guard64_regs (s : Arm64.State) : (execWords (row64Words.take 2) s).regs = s.regs := by
  change (execWords [0x7100047f,0x5400078b] s).regs = _
  rw [exec_cons,cmp_effect]
  change (exec (.bCond .LT 240) ((s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC)).regs = _
  rw [guard_branch]; split <;> rfl

theorem guard32_regs (s : Arm64.State) : (execWords (row32Words.take 2) s).regs = s.regs := by
  change (execWords [0x7100047f,0x5400050b] s).regs = _
  rw [exec_cons,cmp_effect]
  change (exec (.bCond .LT 160) ((s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC)).regs = _
  rw [guard_branch]; split <;> rfl

theorem row_entry64_pc (g : Nat) (s : Arm64.State) (hp : s.pc = 0x10590#64)
    (hn : ((s.regs.read 3).truncate 32).slt 1#32 = false)
    (hg : (4#32).ule ((s.regs.read 3).truncate 32) = decide (g ≠ 0)) :
    (rowEntry64 g s).pc = if g=0 then 0x10630#64 else 0x105cc#64 := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have ha : a.pc = 0x10598#64 := by
    have H := (entry_guard64 s).1; rw [hn, hp] at H; exact H
  have hb : b.pc = 0x105a4#64 := by
    change a.pc+4#64+4#64+4#64 = _; rw [ha]; rfl
  have hr : b.regs.read 3 = s.regs.read 3 := by
    change a.regs.read 3 = _; rw [guard64_regs]
  have hc := (dispatch_four b).1
  change c.pc = _ at hc
  change (if g = 0 then execWords ((row64Words.drop 7).take 2) c else execWords vectorSetup64 c).pc = _
  rw [hr,hg,hb] at hc
  split
  · rename_i h; rw [(short_setup64 c).2.1]; simp [h] at hc; rw [hc]; rfl
  · rename_i h; rw [vector_setup64_pc c]; simp [h] at hc; rw [hc]; rfl

theorem row_entry32_pc (g : Nat) (s : Arm64.State) (hp : s.pc = 0x10690#64)
    (hn : ((s.regs.read 3).truncate 32).slt 1#32 = false)
    (hg : (4#32).ule ((s.regs.read 3).truncate 32) = decide (g ≠ 0)) :
    (rowEntry32 g s).pc = if g=0 then 0x106f0#64 else 0x106c4#64 := by
  let a := execWords (row32Words.take 2) s
  let b := execWords countPrefix32 a
  let c := execWords [0x7100107f,0x54000062] b
  have ha : a.pc = 0x10698#64 := by
    have H := (entry_guard32 s).1; rw [hn,hp] at H; exact H
  have hb : b.pc = 0x1069c#64 := by
    change a.pc+4#64 = _; rw [ha]; rfl
  have hr : b.regs.read 3 = s.regs.read 3 := by
    change a.regs.read 3 = _; rw [guard32_regs]
  have hc := (dispatch_four b).1
  change c.pc = _ at hc
  change (if g = 0 then execWords ((row32Words.drop 5).take 2) c else execWords vectorSetup32 c).pc = _
  rw [hr,hg,hb] at hc
  split
  · rename_i h; rw [(short_setup32 c).2.1]; simp [h] at hc; rw [hc]; rfl
  · rename_i h; rw [vector_setup32_pc c]; simp [h] at hc; rw [hc]; rfl

theorem row64_width_count : ∀ w : Fin 2593,
    ((BitVec.ofNat 32 w.val).zeroExtend 64 &&& 0x7ffffffc) = BitVec.ofNat 64 (4*(w.val/4)) := by native_decide
theorem row64_width_dispatch : ∀ w : Fin 2593, 0<w.val →
    (BitVec.ofNat 32 w.val).slt 1#32=false ∧
    (4#32).ule (BitVec.ofNat 32 w.val)=decide (w.val/4≠0) := by native_decide

/-- Positive-count entry transfers the ABI arguments into the vector-loop registers. -/
theorem row_entry64_vector_regs (g : Nat) (s : Arm64.State) (hg : g≠0) :
    let t := rowEntry64 g s
    t.regs.read 12=s.regs.read 2 ∧
    t.regs.read 13=(((s.regs.read 3).truncate 32).zeroExtend 64 &&& 0x7ffffffc) ∧
    t.regs.read 10=s.regs.read 1 ∧ t.regs.read 11=s.regs.read 0 ∧
    t.readVReg128 2=0x3ff00000000000003ff0000000000000 ∧
    t.readVReg64 0=evalFpCvt32To64 (s.readVReg32 0) ∧
    t.readVReg64 1=evalFpCvt32To64 (s.readVReg32 1) ∧
    t.regs.read 8=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    t.regs.read 9=(((s.regs.read 3).truncate 32).zeroExtend 64 &&& 0x7ffffffc) := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A := guard64_regs s
  have B := prefix64 a
  have C := vector_setup64 c
  have CE : c = if (4#32).ule ((b.regs.read 3).truncate 32) then
      ((b.setPState (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC).setPC (b.pc+4#64+12#64)
      else ((b.setPState (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC).advancePC := by
    change (execWords [0x7100107f,0x54000062] b)=_
    rw [exec_cons,cmp_four_effect]
    change (execWords [0x54000062] ((b.setPState (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC))=_
    change (if ConditionHolds .CS (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2 then _ else _) = _
    rw [cmp_four_ge]
    rfl
  have CR : c.regs=b.regs := by rw [CE]; split <;> rfl
  have CV (r : BitVec 5) : c.readVReg64 r=b.readVReg64 r := by rw [CE]; split <;> rfl
  have AV (r : BitVec 5) : a.readVReg32 r=s.readVReg32 r := by
    change (execWords (row64Words.take 2) s).readVReg32 r=_
    rw [show row64Words.take 2=[0x7100047f,0x5400078b] by decide,exec_cons,cmp_effect]
    change (exec (.bCond .LT 240) _).readVReg32 r=_
    rw [guard_branch]; split <;> rfl
  have BR (r : BitVec 5) (hr : r≠8) : b.regs.read r=s.regs.read r := by
    change (if r=8 then _ else a.regs.read r)=_
    rw [ite_eq_right hr,A]
  have c8 : c.regs.read 8=((s.regs.read 3).truncate 32).zeroExtend 64 := by
    rw [CR,B.2.1,A]
  dsimp only [rowEntry64]
  rw [ite_eq_right hg]
  change (execWords vectorSetup64 c).regs.read 12=s.regs.read 2 ∧
    (execWords vectorSetup64 c).regs.read 13=(((s.regs.read 3).truncate 32).zeroExtend 64 &&& 0x7ffffffc) ∧
    (execWords vectorSetup64 c).regs.read 10=s.regs.read 1 ∧
    (execWords vectorSetup64 c).regs.read 11=s.regs.read 0 ∧
    (execWords vectorSetup64 c).readVReg128 2=0x3ff00000000000003ff0000000000000 ∧
    (execWords vectorSetup64 c).readVReg64 0=evalFpCvt32To64 (s.readVReg32 0) ∧
    (execWords vectorSetup64 c).readVReg64 1=evalFpCvt32To64 (s.readVReg32 1) ∧
    (execWords vectorSetup64 c).regs.read 8=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    (execWords vectorSetup64 c).regs.read 9=(((s.regs.read 3).truncate 32).zeroExtend 64 &&& 0x7ffffffc)
  refine ⟨?_,?_,?_,?_,C.2.2.2.2.2,?_,?_,?_,?_⟩
  · rw [C.2.1,CR,BR 2 (by decide)]
  · rw [C.2.2.1,c8]
  · rw [C.2.2.2.1,CR,BR 1 (by decide)]
  · rw [C.2.2.2.2.1,CR,BR 0 (by decide)]
  · change c.readVReg64 0=_
    rw [CV,B.2.2.1,AV]
  · change c.readVReg64 1=_
    rw [CV,B.2.2.2,AV]
  · change c.regs.read 8=_
    exact c8
  · change c.regs.read 8 &&& 0x7ffffffc=_
    rw [c8]

/-- Both entry paths preserve original ABI pointers for the scalar setup. -/
theorem row_entry64_original_ptrs (g : Nat) (s : Arm64.State) (r : BitVec 5)
    (hr : r=0 ∨ r=1 ∨ r=2) : (rowEntry64 g s).regs.read r=s.regs.read r := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A := guard64_regs s
  have BR : b.regs.read r=s.regs.read r := by
    have h8 : r≠8 := by rcases hr with e|e|e <;> subst r <;> decide
    change (if r=8 then _ else a.regs.read r)=_
    rw [ite_eq_right h8,A]
  have CR : c.regs=b.regs := by
    change (execWords [0x7100107f,0x54000062] b).regs=b.regs
    rw [exec_cons,cmp_four_effect]
    let q := (b.setPState (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC
    change (if ConditionHolds .CS (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2
      then q.setPC (q.pc+12#64) else q.advancePC).regs=b.regs
    split <;> rfl
  unfold rowEntry64
  split
  · change (execWords ((row64Words.drop 7).take 2) c).regs.read r=_
    rcases hr with e|e|e <;> subst r <;> (change c.regs.read _=_; rw [CR]; exact BR)
  · change (execWords vectorSetup64 c).regs.read r=_
    rcases hr with e|e|e <;> subst r <;> (change c.regs.read _=_; rw [CR]; exact BR)

/-- Positive scalar remainder after the vector exit (or short-row entry). -/
theorem row_transition64_tail (g n : Nat) (s : Arm64.State) (hn : n≠0)
    (hp : s.pc=(if g=0 then 0x10630 else 0x10628))
    (hd : s.regs.read 9≠s.regs.read 8) :
    let t := rowTransition64 g n s
    t.pc=0x1064c ∧ t.mem=s.mem ∧
    t.regs.read 11=s.regs.read 2+((s.regs.read 9).truncate 32).zeroExtend 64*12+8 ∧
    t.regs.read 10=s.regs.read 0+(s.regs.read 9 <<< 2) ∧
    t.regs.read 12=s.regs.read 1+(s.regs.read 9 <<< 2) ∧
    t.regs.read 8=s.regs.read 8-s.regs.read 9 ∧
    t.readVReg64 2=0x3ff0000000000000 ∧
    t.readVReg64 0=s.readVReg64 0 ∧ t.readVReg64 1=s.readVReg64 1 := by
  let q := if g=0 then s else execWords ((row64Words.drop 38).take 2) s
  have Q : q.pc=0x10630 ∧ q.mem=s.mem ∧ q.regs=s.regs ∧ q.vregs=s.vregs := by
    dsimp only [q]
    by_cases hg : g=0
    · rw [ite_eq_left hg]
      exact ⟨hp.trans (ite_eq_left hg),rfl,rfl,rfl⟩
    · rw [ite_eq_right hg]
      have E := vector_exit64 s
      have R := vector_exit64_regs s
      refine ⟨?_,E.2,R,?_⟩
      · rw [E.1,ite_eq_right hd,hp,ite_eq_right hg]; rfl
      · change (exec (.bCond .EQ 88) (exec (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 8) .LSL 0) s)).vregs=_
        rw [exit_branch _ _ _ _ (by decide) (by decide)]; split <;> rfl
  have T := tail_setup64 q
  dsimp only [rowTransition64]
  rw [ite_eq_right hn]
  change (execWords tailSetup64 q).pc=_ ∧ _
  refine ⟨by rw [tail_setup64_pc,Q.1]; rfl, Q.2.1,?_,?_,?_,?_,T.2.2.2.2,?_,?_⟩
  · rw [T.1,Q.2.2.1]
  · rw [T.2.1,Q.2.2.1]
  · rw [T.2.2.1,Q.2.2.1]
  · rw [T.2.2.2.1,Q.2.2.1]
  · change (q.vregs.read 0).truncate 64=_
    rw [Q.2.2.2]; rfl
  · change (q.vregs.read 1).truncate 64=_
    rw [Q.2.2.2]; rfl

set_option maxHeartbeats 3000000 in
/-- Short-row entry bypasses the vector body and preserves the widened arguments. -/
theorem row_entry64_short_regs (s : Arm64.State) :
    let t := rowEntry64 0 s
    t.regs.read 8=((s.regs.read 3).truncate 32).zeroExtend 64 ∧ t.regs.read 9=0 ∧
    t.readVReg64 0=evalFpCvt32To64 (s.readVReg32 0) ∧
    t.readVReg64 1=evalFpCvt32To64 (s.readVReg32 1) := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  let q := (b.setPState (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC
  have CE : c=if ConditionHolds .CS (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2
      then q.setPC (q.pc+12#64) else q.advancePC := by
    change (execWords [0x7100107f,0x54000062] b)=_
    rw [exec_cons,cmp_four_effect]; rfl
  have CR : c.regs=b.regs := by rw [CE]; split <;> rfl
  have CV (r : BitVec 5) : c.readVReg64 r=b.readVReg64 r := by
    rw [CE]
    split <;> rfl
  have AV (r : BitVec 5) : a.readVReg32 r=s.readVReg32 r := by
    change (execWords (row64Words.take 2) s).readVReg32 r=_
    rw [show row64Words.take 2=[0x7100047f,0x5400078b] by decide,exec_cons,cmp_effect]
    change (exec (.bCond .LT 240) _).readVReg32 r=_
    rw [guard_branch]; split <;> rfl
  have B := prefix64 a
  have T := short_setup64 c
  change (execWords ((row64Words.drop 7).take 2) c).regs.read 8=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    (execWords ((row64Words.drop 7).take 2) c).regs.read 9=0 ∧
    (execWords ((row64Words.drop 7).take 2) c).readVReg64 0=evalFpCvt32To64 (s.readVReg32 0) ∧
    (execWords ((row64Words.drop 7).take 2) c).readVReg64 1=evalFpCvt32To64 (s.readVReg32 1)
  refine ⟨?_,T.1,?_,?_⟩
  · change c.regs.read 8=_
    rw [CR,B.2.1,guard64_regs]
  · change c.readVReg64 0=_
    rw [CV,B.2.2.1,AV]
  · change c.readVReg64 1=_
    rw [CV,B.2.2.2,AV]

/-- Neither measured entry path changes the callee-saved GPRs (or LR). -/
theorem row_entry64_callee_regs (g : Nat) (s : Arm64.State) (r : BitVec 5)
    (hr : 19≤r.toNat) : (rowEntry64 g s).regs.read r=s.regs.read r := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A := guard64_regs s
  have BR : b.regs.read r=s.regs.read r := by
    have h8 : r≠8 := by intro e; subst r; contradiction
    change (if r=8 then _ else a.regs.read r)=_
    rw [ite_eq_right h8,A]
  have CR : c.regs=b.regs := by
    change (execWords [0x7100107f,0x54000062] b).regs=b.regs
    rw [exec_cons,cmp_four_effect]
    let q := (b.setPState (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2).advancePC
    change (if ConditionHolds .CS (AddWithCarry32 ((b.regs.read 3).truncate 32) (~~~4#32) true).2
      then q.setPC (q.pc+12#64) else q.advancePC).regs=b.regs
    split <;> rfl
  have h9 : r≠9 := by intro e; subst r; contradiction
  have h10 : r≠10 := by intro e; subst r; contradiction
  have h11 : r≠11 := by intro e; subst r; contradiction
  have h12 : r≠12 := by intro e; subst r; contradiction
  have h13 : r≠13 := by intro e; subst r; contradiction
  unfold rowEntry64
  split
  · change (if r=9 then _ else c.regs.read r)=_
    rw [ite_eq_right h9,CR]; exact BR
  · change (if r=13 then _ else if r=12 then _ else if r=11 then _ else if r=10 then _ else if r=9 then _ else c.regs.read r)=_
    rw [ite_eq_right h13,ite_eq_right h12,ite_eq_right h11,ite_eq_right h10,ite_eq_right h9,CR]
    exact BR

theorem transition64_callee_regs (g n : Nat) (s : Arm64.State) (r : BitVec 5)
    (hr : 19≤r.toNat) : (rowTransition64 g n s).regs.read r=s.regs.read r := by
  let q := if g=0 then s else execWords ((row64Words.drop 38).take 2) s
  have Q : q.regs=s.regs := by
    unfold q
    split
    · rfl
    · exact vector_exit64_regs s
  have h8 : r≠8 := by intro e; subst r; contradiction
  have h10 : r≠10 := by intro e; subst r; contradiction
  have h11 : r≠11 := by intro e; subst r; contradiction
  have h12 : r≠12 := by intro e; subst r; contradiction
  change (if n=0 then q else execWords tailSetup64 q).regs.read r=_
  split
  · rw [Q]
  · change (if r=8 then _ else if r=12 then _ else if r=11 then _ else if r=10 then _ else if r=11 then _ else if r=10 then _ else q.regs.read r)=_
    rw [ite_eq_right h8,ite_eq_right h12,ite_eq_right h11,ite_eq_right h10,ite_eq_right h11,ite_eq_right h10,Q]

end StereoApprox.Row
