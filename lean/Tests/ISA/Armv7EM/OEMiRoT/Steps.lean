import NoCompiler.ISA.Armv7EM.Model.Machine

namespace NoCompiler.ISA.Armv7EM.OEMiRoT

set_option maxHeartbeats 4000000

/-- H533 production ELF, linked virtual addresses. Only the explicit arrays are taken
from the file. Padding preserves PC-relative offsets across the unused gap.
See docs/guides/oemirot-erasure.md for provenance and the ELF check. -/
def image : Code := ⟨0x0c0003dc, ⟨
  [0x4607, 0x4688, 0x4691, 0x469a, 0xf000, 0xf868,
    0x2000, 0x4601, 0x4602, 0x4603, 0x4604, 0x4605, 0x4606, 0x4683, 0x4684,
    0x4686, 0x4640, 0x4649, 0x4652, 0x4698, 0x4699, 0x469a, 0x4738] ++
  List.replicate ((0x0c000444 - 0x0c00040a) / 2) 0 ++
  [0x2300, 0x4631, 0x4a09, 0x480a, 0xf7ff, 0xffc6] ++
  List.replicate ((0x0c000470 - 0x0c000450) / 2) 0 ++
  [0x7000, 0x0bf9, 0x03dd, 0x0c00] ++
  List.replicate ((0x0c0004b8 - 0x0c000478) / 2) 0 ++
  [0x2100, 0x4b03, 0x4a03, 0xf843, 0x1b04, 0x4293, 0xd1fb, 0x4770,
    0x0000, 0x3002, 0x4000, 0x3003] ++
  List.replicate ((0x0c000674 - 0x0c0004d0) / 2) 0 ++
  [0x2301, 0x4649, 0xf8d8, 0x2000, 0x480f, 0xf7ff, 0xfead] ++
  List.replicate ((0x0c0006bc - 0x0c000682) / 2) 0 ++
  [0x03dd, 0x0c00]⟩⟩

def suffixPCs : List Addr32 :=
  [0x0c0003dc, 0x0c0003de, 0x0c0003e0, 0x0c0003e2, 0x0c0003e4,
   0x0c0003e8, 0x0c0003ea, 0x0c0003ec, 0x0c0003ee, 0x0c0003f0,
   0x0c0003f2, 0x0c0003f4, 0x0c0003f6, 0x0c0003f8, 0x0c0003fa,
   0x0c0003fc, 0x0c0003fe, 0x0c000400, 0x0c000402, 0x0c000404, 0x0c000406, 0x0c000408,
   0x0c000444, 0x0c000446, 0x0c000448, 0x0c00044a, 0x0c00044c,
   0x0c0004b8, 0x0c0004ba, 0x0c0004bc, 0x0c0004be, 0x0c0004c2, 0x0c0004c4, 0x0c0004c6,
   0x0c000674, 0x0c000676, 0x0c000678, 0x0c00067c, 0x0c00067e]

/-- The first BX is internal. The exit is the BX with a different target. -/
def Inside (s : State) := s.pc ∈ suffixPCs ∧ (s.pc ≠ 0x0c000408 ∨ s.regs 7 = 0x0c0003dd)

abbrev Run := Core.Reach (Step .base image Perm32.top) Inside

theorem advance {s t : State} {Q : State → Prop} (i : Instr)
    (hd : Inside s) (hl : s.halted = false) (hi : image.instr s.pc = some i)
    (hok : InstrOk .base Perm32.top i s)
    (he : exec .base i s = some t) (next : Run Q t) : Run Q s := by
  have hs : Step .base image Perm32.top s t := .exec hl hi hok he
  exact .step hd ⟨t, hs⟩ fun _ h => (Step.det hs h) ▸ next

def atPc (s : State) (pc : Addr32) : State :=
  { s with pc, halted := false, itState := 0 }

set_option maxRecDepth 8000
theorem noIT {s : State} (h : s.itState = 0) : s.inITBlock = false := by
  unfold State.inITBlock
  rw [h]
  rfl

theorem mov {s : State} {Q : State → Prop} (pc : Addr32) (d r : Reg4)
    (hd : d ≠ 15) (hsp : d ≠ 13) (hr : r ≠ 15)
    (hpc : pc ∈ suffixPCs ∧ pc ≠ 0x0c000408)
    (hi : image.instr pc = some (.movReg d r false 2))
    (next : Run Q (atPc (s.setReg d (s.regs r)) (pc + 2))) :
    Run Q (atPc s pc) := by
  refine advance _ ⟨hpc.1,.inl hpc.2⟩ rfl hi ?_ ?_ next
  · unfold InstrOk access
    rw [noIT (s := atPc s pc) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, spWriteOk, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.reg,
      atPc, show Reg4.pc = 15 from rfl, show Reg4.sp = 13 from rfl, hd, hsp, hr]

theorem start (s : State) {Q : State → Prop}
    (next : Run Q (atPc (((((s.setReg 7 (s.regs 0)).setReg 8 (s.regs 1)).setReg 9
      (s.regs 2)).setReg 10 (s.regs 3)).setReg 14 0x0c0003e9) 0x0c0004b8)) :
    Run Q (atPc s 0x0c0003dc) := by
  refine mov 0x0c0003dc 7 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003de 8 1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003e0 9 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003e2 10 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine advance (.bl 208) ⟨by change 0x0c0003e4 ∈ suffixPCs; decide, .inl (by change (0x0c0003e4 : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0003e4 = _; decide +kernel) ?_ ?_ next
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Profile.allowsFeature, Instr.feature, State.advanceIT,
      State.inITBlock, State.setPc, State.setReg, atPc, Reg4.pc, Reg4.lr]

theorem movs {s : State} {Q : State → Prop} (pc : Addr32) (d : Reg4) (v : Word32)
    (hd : d ≠ 15) (hpc : pc ∈ suffixPCs ∧ pc ≠ 0x0c000408)
    (hi : image.instr pc = some (.movImm d v true true none 2))
    (next : Run Q (atPc ((s.setReg d v).setNZC v.msb (v == 0) s.flagC) (pc + 2))) :
    Run Q (atPc s pc) := by
  refine advance _ ⟨hpc.1,.inl hpc.2⟩ rfl hi ?_ ?_ next
  · unfold InstrOk access
    rw [noIT (s := atPc s pc) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.setNZC,
      atPc, show Reg4.pc = 15 from rfl, hd]

def Literals (m : Addr32 → Byte) : Prop :=
  read32 m 0x0c0004c8 = 0x30020000 ∧ read32 m 0x0c0004cc = 0x30034000

theorem init (s : State) {Q : State → Prop} (h : Literals s.mem)
    (next : Run Q (atPc ((((s.setReg 1 0).setNZC false true s.flagC).setReg 3
      0x30020000).setReg 2 0x30034000) 0x0c0004be)) :
    Run Q (atPc s 0x0c0004b8) := by
  simp [Literals] at h
  refine movs 0x0c0004b8 1 0 (by decide) (by decide) (by decide +kernel) ?_
  refine advance (t := atPc (((s.setReg 1 0).setNZC false true s.flagC).setReg 3 0x30020000)
      0x0c0004bc) (.ldrLit .w false 3 12 2)
    ⟨by change 0x0c0004ba ∈ suffixPCs; decide, .inl (by change (0x0c0004ba : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0004ba = _; decide +kernel) ?_ ?_ ?_
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    simp [Profile.allowsFeature, Instr.feature, Perm32.top_canRead]
  · simp [exec, itIllegal, spWriteGuard, spWriteOk, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.setNZC,
      atPc, Reg4.pc, Reg4.sp, alignDown4, aligned32, MemWidth.bytes, loadMemVal]
    rw [h.1]
  refine advance (.ldrLit .w false 2 12 2)
    ⟨by change 0x0c0004bc ∈ suffixPCs; decide, .inl (by change (0x0c0004bc : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0004bc = _; decide +kernel) ?_ ?_ next
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    simp [Profile.allowsFeature, Instr.feature, Perm32.top_canRead]
  · simp [exec, itIllegal, spWriteGuard, spWriteOk, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.setNZC,
      atPc, Reg4.pc, Reg4.sp, alignDown4, aligned32, MemWidth.bytes, loadMemVal]
    rw [h.2]

def Saved (s t : State) : Prop :=
  t.regs 7 = s.regs 7 ∧ t.regs 8 = s.regs 8 ∧ t.regs 9 = s.regs 9 ∧
  t.regs 10 = s.regs 10 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14

def Out (s t : State) : Prop :=
  t.regs 0 = s.regs 8 ∧ t.regs 1 = s.regs 9 ∧ t.regs 2 = s.regs 10 ∧
  t.regs 7 = s.regs 7 ∧ t.regs 13 = s.regs 13 ∧
  ∀ r : Reg4, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 7 → r ≠ 13 → r ≠ 15 → t.regs r = 0

theorem finish (s : State) (hl : s.regs 14 = 0x0c0003e9) :
    Run (fun t => t = atPc t 0x0c000408 ∧ t.mem = s.mem ∧ Out s t) (atPc s 0x0c0004c6) := by
  refine advance (t := atPc s 0x0c0003e8) (.bx 14)
    ⟨by change 0x0c0004c6 ∈ suffixPCs; decide, .inl (by change (0x0c0004c6 : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0004c6 = _; decide +kernel) ?_ ?_ ?_
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Profile.allowsFeature, Instr.feature, State.advanceIT,
      State.inITBlock, State.setPc, State.reg, atPc, Reg4.pc, hl, bxWritePC]
  refine movs 0x0c0003e8 0 0 (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003ea 1 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003ec 2 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003ee 3 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003f0 4 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003f2 5 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003f4 6 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003f6 11 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003f8 12 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003fa 14 0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003fc 0 8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c0003fe 1 9 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c000400 2 10 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c000402 8 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c000404 9 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine mov 0x0c000406 10 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine .done ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r
  intro h0 h1 h2 h7 h13 h15
  have cases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 14 := by
    revert h0 h1 h2 h7 h13 h15
    revert r
    unfold Reg4
    decide
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end NoCompiler.ISA.Armv7EM.OEMiRoT
