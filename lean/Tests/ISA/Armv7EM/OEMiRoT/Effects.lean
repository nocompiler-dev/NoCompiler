import Tests.ISA.Armv7EM.OEMiRoT.Bridge

/-! Instruction effects used in the backwards slice of the public arguments.
Unsupported cases fail the check when a live fact needs them. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

def keeps (r : Reg4) : Instr → Bool
  | .cmpReg .. | .cmpImm .. | .b .. | .bCond .. | .cbz .. | .it .. | .nop .. => true
  | .bl .. => r != 14
  | .push .. => r != 13
  | .addReg d .. | .subReg d .. | .rsbImm d .. | .shiftImm _ d .. | .extend _ _ d ..
  | .mla d .. | .mul d .. | .movImm d .. | .subImm d .. | .addImm d .. | .logReg _ d .. | .logImm _ d .. => r != d
  | .movReg d .. | .ldrLit _ _ d .. => d != 15 && r != d
  | .ldr _ _ d _ (.off _) _ => d != 15 && r != d
  | .str _ _ _ (.off _) _ | .strd _ _ _ (.off _) | .stm _ _ false _ => true
  | .ldrd d e _ (.off _) => r != d && r != e
  | .ldm rn mask wb _ => mask == 3 && r != 0 && r != 1 && (!wb || r != rn)
  | _ => false

private theorem adv (s : State) : s.advanceIT.regs = s.regs := by
  unfold State.advanceIT; split <;> rfl

private theorem put (s : State) (r d : Reg4) (v : Word32) (h : r ≠ d) :
    (s.setReg d v).regs r = s.regs r := by
  unfold State.setReg; split <;> simp [h]

set_option maxHeartbeats 3000000 in
theorem keeps_sound {i : Instr} {s t : State} {r : Reg4}
    (h : keeps r i = true) (he : exec .base i s = some t) :
    t.regs r = s.regs r := by
  cases hf : Profile.base.allowsFeature i.feature
  · simp [exec, hf] at he
  cases hil : itIllegal i s
  case true => simp [exec, hf, hil] at he
  unfold exec at he
  cases skip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV)
  case true =>
    simp only [hf, hil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, skip] at he
    cases he
    simp [adv,State.setPc]
  cases hg : spWriteGuard i s
  · simp [hf,hil,skip,hg] at he
  simp only [hf,hil,skip,hg,Bool.not_true,Bool.false_eq_true,↓reduceIte] at he
  cases i with
  | push mask width =>
    simp [keeps] at h
    simp at he
    obtain ⟨_,_,rfl⟩ := he
    simp [adv,State.setPc,Reg4.sp,put,State.setMem,h]
  | ldm rn mask wb width =>
    simp [keeps] at h
    obtain ⟨⟨⟨rfl,h0⟩,h1⟩,hw⟩ := h
    have idx : regListIndices 3#16 = [0,1] := by decide
    cases wb <;> simp at hw
    all_goals
      simp [idx, loadRegs, Reg4.pc] at he
      repeat' (split at he)
      all_goals obtain ⟨_, _, rfl⟩ := he
      all_goals simp [adv, State.setPc, put, *]
  | ldr size signed d rn mode width =>
    cases mode <;> simp [keeps] at h
    obtain ⟨hd,hr⟩ := h
    have hpc : d ≠ Reg4.pc := hd
    simp [evalAddrMode, hpc] at he
    obtain ⟨_,rfl⟩ := he
    simp [adv, State.setPc, put, hr]
  | str size rt rn mode width =>
    cases mode <;> simp [keeps] at h
    simp [evalAddrMode] at he
    obtain ⟨_, rfl⟩ := he
    simp [adv, State.setPc, State.setMem]
  | strd rt rt2 rn mode =>
    cases mode <;> simp [keeps] at h
    simp [evalDualMode] at he
    obtain ⟨_,rfl⟩ := he
    simp [adv, State.setPc, State.setMem]
  | ldrd rt rt2 rn mode =>
    cases mode <;> simp [keeps] at h
    simp [evalDualMode] at he
    obtain ⟨_, rfl⟩ := he
    simp [adv, State.setPc, put, h.1, h.2]
  | stm rn rl wb width =>
    cases wb <;> simp [keeps] at h
    simp at he
    obtain ⟨_, _, rfl⟩ := he
    simp [adv, State.setPc, State.setMem]
  | ldrLit size signed d imm width =>
    simp [keeps] at h
    have hpc : d ≠ Reg4.pc := h.1
    simp [hpc] at he
    obtain ⟨_,rfl⟩ := he
    simp [adv, State.setPc, put, h.2]
  | _ =>
    simp [keeps] at h
    all_goals
      try obtain ⟨hd, hr⟩ := h
      try dsimp only at he
      repeat' (split at he)
      all_goals try cases he
      all_goals simp_all only [adv, State.setPc, State.setNZCV, State.setNZC, Reg4.lr,
        Reg4.pc, beq_iff_eq, Fin.ext_iff]
      all_goals apply put; simp_all [Fin.ext_iff]

abbrev vectorSlot : Addr32 := 0x3002021c

def noStore : Instr → Bool
  | .cmpReg .. | .bCond .. | .bl .. => true
  | .ldr _ _ d _ (.off _) _ | .ldrLit _ _ d .. => d != 15
  | _ => false

set_option maxHeartbeats 1500000 in
theorem noStore_sound {i : Instr} {s t : State} (h : noStore i = true)
    (it : s.itState = 0) (he : exec .base i s = some t) : t.mem = s.mem := by
  have hn := noIT it
  cases i with
  | ldr size signed d rn m width =>
    cases m <;> simp [noStore] at h
    have hp : d ≠ Reg4.pc := h
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, hn, evalAddrMode, hp] at he
    obtain ⟨_, _, rfl⟩ := he
    simp [State.setPc]
  | ldrLit size signed d imm width =>
    simp [noStore] at h
    have hp : d ≠ Reg4.pc := h
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, hn, hp] at he
    obtain ⟨_, _, rfl⟩ := he
    simp [State.setPc]
  | _ =>
    simp [noStore] at h
    all_goals
      simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, hn, spWriteGuard] at he
      repeat' (split at he)
      all_goals try obtain ⟨_,he⟩ := he
      all_goals try cases he
      all_goals simp [State.setPc, State.setNZCV]

theorem storeWord {s t : State} {d n : Reg4} {width : Nat}
    (hd : d ≠ 15) (hn : n ≠ 15) (it : s.itState = 0)
    (he : exec .base (.str .w d n (.off 0) width) s = some t) :
    t.mem = writeLE s.mem (s.regs n) (s.regs d).toNat 4 := by
  simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, noIT it,
    spWriteGuard, evalAddrMode, show Reg4.pc = 15 from rfl, hd, hn, State.reg, MemWidth.bytes] at he
  obtain ⟨_,rfl⟩ := he
  simp [State.setPc, State.setMem]

theorem readBack (m : Addr32 → Byte) (v : Word32) :
    read32 (writeLE m vectorSlot v.toNat 4) vectorSlot = v := by
  unfold read32
  rw [readLE_writeLE_same _ _ _ (by decide), Nat.mod_eq_of_lt (by exact v.isLt)]
  simp

theorem otherWord (m : Addr32 → Byte) (v : Word32) :
    read32 (writeLE m 0x30020000 v.toNat 4) vectorSlot = read32 m vectorSlot := by
  unfold read32
  apply congrArg
  apply readLE_congr
  intro i hi
  apply writeLE_other
  simp [vectorSlot, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
