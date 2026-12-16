import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Val
import Arm64.Trusted.ISA.Decode
import Arm64.Trusted.ISA.Eval
import Std.Tactic.BVDecide

/-! Initial row setup for the original and guarded NEON versions of
    `CostmapLayer::updateWithMax`. -/
namespace Nav2.MergeEight.OuterEntry
set_option maxRecDepth 2048
open Arm64

private def step (s : State) (w : BitVec 32) : State :=
  match decode w with
  | some i => execInstWithSvc id i s
  | none => s.setStatus (.Exception "invalid instruction")

private theorem relocate (s : State) :
    step s 0x14003f38 = execInstWithSvc id (.b 64736) s := rfl

private theorem firstCompare (s : State) :
    step s 0x6b1702bf = execInstWithSvc id
      (.addSubShift .W32 .SUBS .xzr (.gpr 21#5) (.gpr 23#5) .LSL 0) s := rfl

private theorem firstBranch (s : State) (right : Bool) :
    step s (if right then 0x54f81c0a else 0x5400030a) =
      execInstWithSvc id (.bCond .GE (if right then -64640 else 96)) s := by
  cases right <;> rfl

private theorem layerLoad (s : State) :
    step s 0xf9408a86 = execInstWithSvc id
      (.ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 20#5) 272)) s := rfl

private theorem initialIndex (s : State) :
    step s 0x1b005aa9 = execInstWithSvc id
      (.dataProc3 .W32 .MADD (.gpr 9#5) (.gpr 21#5) (.gpr 0#5) (.gpr 22#5)) s := rfl

private theorem initialOffset (s : State) :
    step s 0x4b160302 = execInstWithSvc id
      (.addSubShift .W32 .SUB (.gpr 2#5) (.gpr 24#5) (.gpr 22#5) .LSL 0) s := rfl


private theorem signedGE (a b : BitVec 32) :
    ConditionHolds .GE (AddWithCarry32 a (~~~b) true).snd = b.sle a := by
  simp only [ConditionHolds, AddWithCarry32]
  bv_decide

private def firstGate (s : State) (right : Bool) :=
  let t := if right then step s 0x14003f38 else s
  let u := step t 0x6b1702bf
  step u (if right then 0x54f81c0a else 0x5400030a)

theorem firstGateEffect (s : State) (right : Bool) :
    let t := firstGate s right
    let done := (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5))
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status ∧
      t.pc = s.pc + (if done then 100 else if right then 64744 else 8) := by
  simp only [firstGate, firstBranch, firstCompare, relocate]
  cases right <;>
    simp (config := { ground := true }) [
      execInstWithSvc, evalAddSub, shiftVal, shift32, signedGE, State.readReg32,
      State.readReg64, State.writeReg, State.writeReg64, State.readReg, RegFile.read, State.advancePC, State.setPC, State.setPState, BitVec.add_assoc]
  all_goals split <;> (try simp_all) <;> bv_omega


private def initializeRow (s : State) (right : Bool) : State :=
  let t := if right then step s 0xf9408a86 else s
  step (step t 0x1b005aa9) 0x4b160302

private theorem sub32 (a b : BitVec 32) :
    (AddWithCarry32 a (~~~b) true).fst = a - b := by
  simp only [AddWithCarry32]
  bv_decide

private theorem loadTable (s : State)
    (readable : s.mem.canRead (s.readReg64 (.gpr 20#5) + 272) 8 = true) :
    step s 0xf9408a86 =
      (s.writeReg64 (.gpr 6#5) (s.mem.read64 (s.readReg64 (.gpr 20#5) + 272))).advancePC := by
  simp only [layerLoad, execInstWithSvc]
  simp [execLdr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    State.writeReg, Memory.readSized]
  change s.mem.canRead (s.readReg64 (.gpr 20#5) + 272) 8 = false → _
  rw [readable]
  intro impossible
  cases impossible

private theorem madd (u : State) : step u 0x1b005aa9 =
      (u.writeReg64 (.gpr 9#5)
        ((u.readReg32 (.gpr 22#5) + u.readReg32 (.gpr 21#5) * u.readReg32 (.gpr 0#5)).zeroExtend 64)).advancePC := by
  rw [initialIndex]
  change NoCompiler.ISA.AArch64.exec (.dataProc3 .W32 .MADD _ _ _ _) u = _
  have eq := NoCompiler.ISA.AArch64.Typed.exec_madd .W32 false (.gpr 9#5) (.gpr 21#5)
    (.gpr 0#5) (.gpr 22#5) u
  simp only [Bool.false_eq_true, ite_false, NoCompiler.ISA.AArch64.Typed.atWidth] at eq
  rw [eq]
  congr 3
  change (u.readReg64 (.gpr 22#5) + u.readReg64 (.gpr 21#5) * u.readReg64 (.gpr 0#5)).setWidth 32 = _
  rw [BitVec.setWidth_add (i := 32) _ _ (by decide), BitVec.setWidth_mul (i := 32) _ _ (by decide)]
  rfl

private theorem initializeRowEffect (s : State) (right : Bool)
    (readable : right = true → s.mem.canRead (s.readReg64 (.gpr 20#5) + 272) 8 = true) :
    let t := initializeRow s right
    t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 (.gpr 9#5) =
      (s.readReg32 (.gpr 22#5) + s.readReg32 (.gpr 21#5) * s.readReg32 (.gpr 0#5)).zeroExtend 64 ∧
    t.readReg64 (.gpr 2#5) =
      (s.readReg32 (.gpr 24#5) - s.readReg32 (.gpr 22#5)).zeroExtend 64 ∧
    t.readReg64 (.gpr 6#5) =
      (if right then s.mem.read64 (s.readReg64 (.gpr 20#5) + 272) else s.readReg64 (.gpr 6#5)) ∧
    t.pc = s.pc + (if right then 12 else 8) := by
  cases right
  · simp only [initializeRow, Bool.false_eq_true, ite_false, madd, initialOffset]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, shiftVal, shift32, sub32,
      State.readReg32, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, BitVec.add_assoc]
  · have load := loadTable s (readable rfl)
    simp only [initializeRow, ite_true, load, madd, initialOffset]
    simp (config := { ground := true }) [execInstWithSvc, evalAddSub, shiftVal, shift32, sub32,
      State.readReg32, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, BitVec.add_assoc]


private def beginRows (s : State) (right : Bool) : State :=
  let t := firstGate s right
  if (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5)) then t else initializeRow t right

theorem pairedInitialRows (s r : State)
    (leftPC : s.pc = 0xedb10) (rightPC : r.pc = 0xedb10)
    (regs : s.regs = r.regs) (mem : s.mem = r.mem)
    (readable : (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5)) = false →
      s.mem.canRead (s.readReg64 (.gpr 20#5) + 272) 8 = true) :
    let u := beginRows s false
    let v := beginRows r true
    let done := (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5))
    u.mem = v.mem ∧ u.readReg64 (.gpr 9#5) = v.readReg64 (.gpr 9#5) ∧
    u.readReg64 (.gpr 2#5) = v.readReg64 (.gpr 2#5) ∧
    (done = false → v.readReg64 (.gpr 6#5) = s.mem.read64 (s.readReg64 (.gpr 20#5) + 272)) ∧
    u.pc = (if done then 0xedb74 else 0xedb20) ∧
    v.pc = (if done then 0xedb74 else 0xfd804) := by
  let l := firstGate s false
  let r' := firstGate r true
  obtain ⟨lm, lr, _, lp⟩ := firstGateEffect s false
  obtain ⟨rm, rr, _, rp⟩ := firstGateEffect r true
  change l.mem = s.mem at lm
  change r'.mem = r.mem at rm
  change l.regs = s.regs at lr
  change r'.regs = r.regs at rr
  have same32 (i : BitVec 5) : s.readReg32 (.gpr i) = r.readReg32 (.gpr i) := by
    simp only [State.readReg32, State.readReg64, State.readReg, regs]
  have sameGate32 (i : BitVec 5) : l.readReg32 (.gpr i) = r'.readReg32 (.gpr i) := by
    simp only [State.readReg32, State.readReg64, State.readReg, lr, rr, regs]
  have sameGate64 (i : BitVec 5) : l.readReg64 (.gpr i) = r'.readReg64 (.gpr i) := by
    simp only [State.readReg64, State.readReg, lr, rr, regs]
  have table : r'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) := by
    simp only [State.readReg64, State.readReg, rr, regs]
  have done : (r.readReg32 (.gpr 23#5)).sle (r.readReg32 (.gpr 21#5)) =
      (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5)) := by
    rw [← same32, ← same32]
  rw [leftPC] at lp
  rw [rightPC, done] at rp
  dsimp only [beginRows]
  rw [done]
  cases h : (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5))
  · have access : r'.mem.canRead (r'.readReg64 (.gpr 20#5) + 272) 8 = true := by
      rw [rm, ← mem, table]
      exact readable h
    obtain ⟨lmem, _, l9, l2, _, lpc⟩ := initializeRowEffect l false (fun impossible => nomatch impossible)
    obtain ⟨rmem, _, r9, r2, r6, rpc⟩ := initializeRowEffect r' true (fun _ => access)
    simp only [h, Bool.false_eq_true, ite_false] at lp rp
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨lmem.trans (lm.trans (mem.trans (rm.symm.trans rmem.symm))), ?_, ?_, ?_, ?_, ?_⟩
    · rw [l9, r9, sameGate32, sameGate32, sameGate32]
    · rw [l2, r2, sameGate32, sameGate32]
    · intro _
      rw [r6, rm, ← mem, table]
      rfl
    · rw [lpc]
      change l.pc = _ at lp
      rw [lp]
      rfl
    · rw [rpc]
      change r'.pc = _ at rp
      rw [rp]
      rfl
  · simp only [ite_true]
    exact ⟨lm.trans (mem.trans rm.symm), sameGate64 9, sameGate64 2,
      (fun impossible => nomatch impossible), by simpa [h] using lp, by simpa [h] using rp⟩


private theorem initializeRowPreserves (s : State) (right : Bool) (i : BitVec 5)
    (not2 : i ≠ 2#5) (not6 : i ≠ 6#5) (not9 : i ≠ 9#5)
    (readable : right = true → s.mem.canRead (s.readReg64 (.gpr 20#5) + 272) 8 = true) :
    (initializeRow s right).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  cases right
  · simp only [initializeRow, Bool.false_eq_true, ite_false, madd, initialOffset]
    simp [execInstWithSvc, evalAddSub, shiftVal, shift32, sub32, State.readReg32,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, not2, not9, Ne.symm not2, Ne.symm not9]
  · have load := loadTable s (readable rfl)
    simp only [initializeRow, ite_true, load, madd, initialOffset]
    simp [execInstWithSvc, evalAddSub, shiftVal, shift32, sub32, State.readReg32,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, not2, not6, not9,
      Ne.symm not2, Ne.symm not6, Ne.symm not9]

theorem beginRowsPreserves (s : State) (right : Bool) (i : BitVec 5)
    (not2 : i ≠ 2#5) (not6 : i ≠ 6#5) (not9 : i ≠ 9#5)
    (readable : right = true → (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5)) = false →
      s.mem.canRead (s.readReg64 (.gpr 20#5) + 272) 8 = true) :
    (beginRows s right).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let t := firstGate s right
  obtain ⟨mem, regs, _, _⟩ := firstGateEffect s right
  change t.mem = s.mem at mem
  change t.regs = s.regs at regs
  have same (r : BitVec 5) : t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp only [State.readReg64, State.readReg, regs]
  simp only [beginRows]
  cases h : (s.readReg32 (.gpr 23#5)).sle (s.readReg32 (.gpr 21#5))
  · simp only [Bool.false_eq_true, ite_false]
    have load (candidate : right = true) : t.mem.canRead (t.readReg64 (.gpr 20#5) + 272) 8 = true := by
      rw [mem, same]
      exact readable candidate h
    exact (initializeRowPreserves t right i not2 not6 not9 load).trans (same i)
  · exact same i

end Nav2.MergeEight.OuterEntry
