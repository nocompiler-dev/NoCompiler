import Tests.ISA.Armv7EM.OEMiRoT.Bridge

/-! Fail closed on unclassified SP effects. Ordinary IT skips preserve SP.
Only unconditional stack adjustments are used to certify a change of depth. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

def steady : Instr → Bool
  | .cmpReg .. | .cmpImm .. | .b .. | .bCond .. | .cbz .. | .bl .. | .blx ..
  | .it .. | .nop .. | .str _ _ _ (.off _) _ | .strd _ _ _ (.off _) | .stm _ _ false _ => true
  | .movImm d .. | .movReg d .. | .ldrLit _ _ d .. | .ldr _ _ d _ (.off _) _
  | .addImm d .. | .subImm d .. | .addReg d .. | .subReg d .. | .rsbImm d ..
  | .logReg _ d .. | .logImm _ d .. | .shiftImm _ d .. | .extend _ _ d ..
  | .mla d .. | .mul d .. => d != 13 && d != 15
  | .ldrd d e _ (.off _) => d != 13 && e != 13
  | .ldm _ mask false _ => mask == 3
  | _ => false

private theorem advance (s : State) : s.advanceIT.regs = s.regs := by
  unfold State.advanceIT; split <;> rfl

private theorem putSP (s : State) (r : Reg4) (v : Word32) (h : r ≠ 13) :
    (s.setReg r v).regs 13 = s.regs 13 := by
  unfold State.setReg; split <;> simp [Ne.symm h]

set_option maxHeartbeats 4000000 in
theorem steady_sound {s t : State} {i : Instr}
    (h : steady i = true) (he : exec .base i s = some t) : t.regs 13 = s.regs 13 := by
  cases hf : Profile.base.allowsFeature i.feature
  · simp [exec, hf] at he
  cases hil : itIllegal i s
  case true => simp [exec, hf, hil] at he
  unfold exec at he
  cases skip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV)
  case true =>
    simp only [hf, hil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, skip] at he
    cases he
    simp [advance, State.setPc]
  cases hg : spWriteGuard i s
  · simp [hf,hil,skip,hg] at he
  simp only [hf,hil,skip,hg,Bool.not_true,Bool.false_eq_true,↓reduceIte] at he
  cases i with
  | ldm rn mask wb width =>
    cases wb <;> simp [steady] at h
    subst mask
    have idx : regListIndices 3#16 = [0,1] := by decide
    simp [idx, loadRegs, Reg4.pc] at he
    obtain ⟨_,_,rfl⟩ := he
    simp [advance, State.setPc, putSP]
  | ldr _ _ _ _ m _ | str _ _ _ m _ | ldrd _ _ _ m | strd _ _ _ m =>
    cases m <;> simp [steady] at h
    all_goals
      try obtain ⟨ha,hb⟩ := h
      simp [evalAddrMode, evalDualMode, Reg4.pc, *] at he
      obtain ⟨_, rfl⟩ := he
      simp [advance, State.setPc, State.setMem, putSP, *]
  | stm rn mask wb width =>
    cases wb <;> simp [steady] at h
    simp at he
    obtain ⟨_,_,rfl⟩ := he
    simp [advance,State.setPc,State.setMem]
  | _ =>
    simp [steady] at h
    all_goals
      try obtain ⟨ha,hb⟩ := h
      try simp only [beq_iff_eq, Reg4.pc, *] at he
      repeat' split at he
      all_goals
        try contradiction
        try cases he <;> simp [advance, State.setPc, State.setNZC, State.setNZCV,
          putSP, Reg4.lr, *]

def change : Instr → Option Word32
  | .addImm d n v .. => if d == 13 && n == 13 then some v else none
  | .subImm d n v .. => if d == 13 && n == 13 then some (-v) else none
  | .push mask _ => some (-BitVec.ofNat 32 (4 * popcount16 mask))
  | .pop mask _ => some (BitVec.ofNat 32 (4 * popcount16 mask))
  | _ => none

def delta (i : Instr) := if steady i then some 0#32 else change i

private theorem minus (x y : Word32) : (addWithCarry x (~~~y) true).1 = x + -y := by
  simp only [addWithCarry, ↓reduceIte]
  bv_omega

private theorem plus (x y : Word32) : (addWithCarry x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [addWithCarry, BitVec.toNat_add]

private theorem setSP (s : State) (v : Word32) : (s.setReg 13 v).regs 13 = v := by
  simp [State.setReg,Reg4.pc]

theorem delta_sound {s t : State} {i : Instr} {k : Word32}
    (hd : delta i = some k) (it : steady i = false → s.itState = 0)
    (he : exec .base i s = some t) : t.regs 13 = s.regs 13 + k := by
  unfold delta at hd
  split at hd
  · cases hd
    simpa using steady_sound (by assumption) he
  have clear := noIT (it (by simp_all))
  cases i with
  | addImm d n v sf sup w | subImm d n v sf sup w =>
    simp [change] at hd
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hd
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, clear, Reg4.pc] at he
    obtain ⟨_,rfl⟩ := he
    split <;> simp [advance, State.setPc, State.setNZCV, setSP, plus, minus, State.reg, Reg4.pc]
  | push mask w =>
    simp [change] at hd
    subst k
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, clear, spWriteGuard] at he
    obtain ⟨_,_,rfl⟩ := he
    simp [advance,State.setPc,Reg4.sp,setSP,State.reg,Reg4.pc,BitVec.sub_eq_add_neg]
  | pop mask w =>
    simp [change] at hd
    subst k
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, clear, spWriteGuard] at he
    obtain ⟨_,_,he⟩ := he
    split at he
    · cases he
      simp [advance,State.setPc,Reg4.sp,setSP,State.reg,Reg4.pc]
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
      simp [advance,State.setPc,Reg4.sp,setSP,State.reg,Reg4.pc]
  | _ => simp [change] at hd

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
