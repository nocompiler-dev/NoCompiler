import RelaxPush
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def DB : Dom := [(0x2259c4,20),(0x2259e4,32)]
def DQ : Dom := [(0x2259c4,56)]
def nextB : Dom := [(0x225a80,4),(0x2259d8,12)]
def nextQ : Dom := [(0x225a58,12)]
def rust : Code := ⟨0x2259c4, #[
  0xf8687a88#32, 0xf8697a89#32, 0xeb09011f#32, 0x540000a3#32,
  0x17ffffa7#32, 0x91000508#32, 0xeb09011f#32, 0x54fff480#32,
  0x9100176a#32, 0x8b0a010a#32, 0xeb19015f#32, 0x54002728#32,
  0xf86a7a8a#32, 0x2a0a03eb#32, 0xeb1b017f#32, 0x54002602#32,
  0xf85a03ad#32, 0x8b4a838a#32, 0xf86b79ac#32, 0xeb0c015f#32,
  0x54fffe22#32, 0xf85983ac#32, 0x910006b5#32, 0xf82b79aa#32,
  0xaa0a816a#32, 0xf1000abf#32, 0xf82b7993#32, 0xaa1503eb#32,
  0x54000203#32, 0xaa1503ec#32, 0xd341fd8b#32, 0xeb1a017f#32,
  0x54002022#32, 0xf86b7acd#32, 0xeb0a01bf#32, 0x54000109#32,
  0xeb1a019f#32, 0x54002022#32, 0xf1000d9f#32, 0xf82c7acd#32,
  0xaa0b03ec#32, 0x54fffea8#32, 0x14000002#32, 0xaa0c03eb#32,
  0xeb1a017f#32, 0x540023c2#32, 0xf82b7aca#32, 0x17ffffd6#32]⟩
def packed : Code := ⟨0x2259c4, #[
  0x8b080e8a#32, 0xa9402548#32, 0xf85a03ad#32, 0x91001760#32,
  0xeb09011f#32, 0x54fff4c2#32, 0x8b00010a#32, 0xeb19015f#32,
  0x54002788#32, 0xf86a7a8a#32, 0x91000508#32, 0x2a0a03eb#32,
  0xeb1b017f#32, 0x54002642#32, 0xf86b79ac#32, 0x8b4a838a#32,
  0xeb2c415f#32, 0x54000282#32, 0xaa13814c#32, 0x910006b5#32,
  0xf82b79ac#32, 0xaa0a816a#32, 0xaa1503eb#32, 0xeb1a017f#32,
  0x54002662#32, 0xf100057f#32, 0x54000149#32, 0x9100096c#32,
  0xd342fd8c#32, 0xf86c7ace#32, 0xeb0a01df#32, 0x540000a9#32,
  0xf82b7ace#32, 0xaa0c03eb#32, 0xf100057f#32, 0x54ffff08#32,
  0xf82b7aca#32, 0xeb09011f#32, 0x54fffc03#32, 0x17ffff84#32]⟩

abbrev input (s : State) := s.regs.read 20
abbrev limit (s : State) := s.regs.read 25
abbrev nodes (s : State) := s.regs.read 27
abbrev loc (s : State) (x : W) := input s + (x <<< 3)
abbrev frameSlot (s : State) := s.regs.read 29 + 0xffffffffffffffa0

def E (s : State) (pc : W) (f : PState) (z x y a b d : W) : State :=
  { s with pc, pstate := f, status := .Running
           regs := ⟨fun k => if k = 0 then z else if k = 8 then x else if k = 9 then y else
             if k = 10 then a else if k = 11 then b else if k = 13 then d else s.regs.read k⟩ }
variable {s : State} {pc z x y a b d v : W} {f : PState}

theorem put0 :
    (E s pc f z x y a b d).writeReg64 (.gpr 0) v = E s pc f v x y a b d := by
  simp only [State.writeReg64,E,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 0#5 <;> simp [hw]

theorem put8 :
    (E s pc f z x y a b d).writeReg64 (.gpr 8) v = E s pc f z v y a b d := by
  simp only [State.writeReg64,E,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 8#5 <;> simp [hw]

theorem put9 :
    (E s pc f z x y a b d).writeReg64 (.gpr 9) v = E s pc f z x v a b d := by
  simp only [State.writeReg64,E,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 9#5 <;> simp [hw]

theorem put10 :
    (E s pc f z x y a b d).writeReg64 (.gpr 10) v = E s pc f z x y v b d := by
  simp only [State.writeReg64,E,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 10#5 <;> simp [hw]

theorem put11 :
    (E s pc f z x y a b d).writeReg64 (.gpr 11) v = E s pc f z x y a v d := by
  simp only [State.writeReg64,E,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 11#5 <;> simp [hw]

theorem put13 :
    (E s pc f z x y a b d).writeReg64 (.gpr 13) v = E s pc f z x y a b v := by
  simp only [State.writeReg64,E,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 13#5 <;> simp [hw]
theorem B9c4 (h : s.mem.canRead (loc s x) 8 = true) : Steps DB rust (E s 0x2259c4 f z x y a b d)
    (E s 0x2259c8 f z (s.mem.read64 (loc s x)) y a b d) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.RegOffset (.gpr 20) (.gpr 8) .UXTX 3))
    (by change DB.mem 0x2259c4; decide) rfl rfl
    (by change instrAt rust 0x2259c4 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (loc s x) 8) then _ else ((E s 0x2259c4 f z x y a b d).writeReg64 (.gpr 8) (s.mem.read64 (loc s x))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem B9c8 (h : s.mem.canRead (loc s y) 8 = true) : Steps DB rust (E s 0x2259c8 f z x y a b d)
    (E s 0x2259cc f z x (s.mem.read64 (loc s y)) a b d) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 9) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 3))
    (by change DB.mem 0x2259c8; decide) rfl rfl
    (by change instrAt rust 0x2259c8 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (loc s y) 8) then _ else ((E s 0x2259c8 f z x y a b d).writeReg64 (.gpr 9) (s.mem.read64 (loc s y))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put9]
  rfl

theorem B9cc : Steps DB rust (E s 0x2259cc f z x y a b d)
    (E s 0x2259d0 (cmp x y) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)
    (by change DB.mem 0x2259cc; decide) rfl rfl
    (by change instrAt rust 0x2259cc = _; decide +kernel) trivial ?_
  rfl

theorem B9d0 : Steps DB rust (E s 0x2259d0 f z x y a b d)
    (E s (if ConditionHolds .CC f then 0x2259e4 else 0x2259d4) f z x y a b d) := by
  refine Push.single (.bCond .CC 0x14)
    (by change DB.mem 0x2259d0; decide) rfl rfl
    (by change instrAt rust 0x2259d0 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CC f then _ else _) = _
  split <;> rfl

theorem B9d4 : Steps DB rust (E s 0x2259d4 f z x y a b d)
    (E s 0x225870 f z x y a b d) := by
  refine Push.single (.b 0xfffffffffffffe9c)
    (by change DB.mem 0x2259d4; decide) rfl rfl
    (by change instrAt rust 0x2259d4 = _; decide +kernel) trivial ?_
  change E s (0x2259d4 + 0xfffffffffffffe9c : W) f z x y a b d = _
  rw [show (0x2259d4 + 0xfffffffffffffe9c : W) = 0x225870 by decide]

theorem B9e4 : Steps DB rust (E s 0x2259e4 f z x y a b d)
    (E s 0x2259e8 f z x y (nodes s + 5) b d) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 10) (.gpr 27) 5 false)
    (by change DB.mem 0x2259e4; decide) rfl rfl
    (by change instrAt rust 0x2259e4 = _; decide +kernel) trivial ?_
  change ((E s 0x2259e4 f z x y a b d).writeReg64 (.gpr 10) (AddWithCarry64 (nodes s) 5 false).1).advancePC = _
  simp only [plus, put10]
  rfl

theorem B9e8 : Steps DB rust (E s 0x2259e8 f z x y a b d)
    (E s 0x2259ec f z x y (x+a) b d) := by
  refine Push.single (.addSubShift .W64 .ADD (.gpr 10) (.gpr 8) (.gpr 10) .LSL 0)
    (by change DB.mem 0x2259e8; decide) rfl rfl
    (by change instrAt rust 0x2259e8 = _; decide +kernel) trivial ?_
  change ((E s 0x2259e8 f z x y a b d).writeReg64 (.gpr 10) (AddWithCarry64 x (a <<< 0) false).1).advancePC = _
  simp only [BitVec.shiftLeft_zero, plus, put10]
  rfl

theorem B9ec : Steps DB rust (E s 0x2259ec f z x y a b d)
    (E s 0x2259f0 (cmp a (limit s)) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 25) .LSL 0)
    (by change DB.mem 0x2259ec; decide) rfl rfl
    (by change instrAt rust 0x2259ec = _; decide +kernel) trivial ?_
  rfl

theorem B9f0 : Steps DB rust (E s 0x2259f0 f z x y a b d)
    (E s (if ConditionHolds .HI f then 0x225ed4 else 0x2259f4) f z x y a b d) := by
  refine Push.single (.bCond .HI 0x4e4)
    (by change DB.mem 0x2259f0; decide) rfl rfl
    (by change instrAt rust 0x2259f0 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split <;> rfl

theorem B9f4 (h : s.mem.canRead (loc s a) 8 = true) : Steps DB rust (E s 0x2259f4 f z x y a b d)
    (E s 0x2259f8 f z x y (s.mem.read64 (loc s a)) b d) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 10) (.RegOffset (.gpr 20) (.gpr 10) .UXTX 3))
    (by change DB.mem 0x2259f4; decide) rfl rfl
    (by change instrAt rust 0x2259f4 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (loc s a) 8) then _ else ((E s 0x2259f4 f z x y a b d).writeReg64 (.gpr 10) (s.mem.read64 (loc s a))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put10]
  rfl

theorem B9f8 : Steps DB rust (E s 0x2259f8 f z x y a b d)
    (E s 0x2259fc f z x y a (Pop.w32 a) d) := by
  refine Push.single (.logicalShift .W32 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0)
    (by change DB.mem 0x2259f8; decide) rfl rfl
    (by change instrAt rust 0x2259f8 = _; decide +kernel) trivial ?_
  change ((E s 0x2259f8 f z x y a b d).writeReg64 (.gpr 11) (Pop.w32 (Pop.w32 (0#64 ||| ((((Pop.w32 a).truncate 32) <<< 0).zeroExtend 64))))).advancePC = _
  simp only [w32_mov, put11]
  rfl

theorem B9fc : Steps DB rust (E s 0x2259fc f z x y a b d)
    (E s 0x225a00 (cmp b (nodes s)) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 27) .LSL 0)
    (by change DB.mem 0x2259fc; decide) rfl rfl
    (by change instrAt rust 0x2259fc = _; decide +kernel) trivial ?_
  rfl

theorem Ba00 : Steps DB rust (E s 0x225a00 f z x y a b d)
    (E s (if ConditionHolds .CS f then 0x225ec0 else 0x225a04) f z x y a b d) := by
  refine Push.single (.bCond .CS 0x4c0)
    (by change DB.mem 0x225a00; decide) rfl rfl
    (by change instrAt rust 0x225a00 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem Ba80 : Steps nextB rust (E s 0x225a80 f z x y a b d)
    (E s 0x2259d8 f z x y a b d) := by
  refine Push.single (.b 0xffffffffffffff58)
    (by change nextB.mem 0x225a80; decide) rfl rfl
    (by change instrAt rust 0x225a80 = _; decide +kernel) trivial ?_
  change E s (0x225a80 + 0xffffffffffffff58 : W) f z x y a b d = _
  rw [show (0x225a80 + 0xffffffffffffff58 : W) = 0x2259d8 by decide]

theorem B9d8 : Steps nextB rust (E s 0x2259d8 f z x y a b d)
    (E s 0x2259dc f z (x+1) y a b d) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 1 false)
    (by change nextB.mem 0x2259d8; decide) rfl rfl
    (by change instrAt rust 0x2259d8 = _; decide +kernel) trivial ?_
  change ((E s 0x2259d8 f z x y a b d).writeReg64 (.gpr 8) (AddWithCarry64 x 1 false).1).advancePC = _
  simp only [plus, put8]
  rfl

theorem B9dc : Steps nextB rust (E s 0x2259dc f z x y a b d)
    (E s 0x2259e0 (cmp x y) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)
    (by change nextB.mem 0x2259dc; decide) rfl rfl
    (by change instrAt rust 0x2259dc = _; decide +kernel) trivial ?_
  rfl

theorem B9e0 : Steps nextB rust (E s 0x2259e0 f z x y a b d)
    (E s (if ConditionHolds .EQ f then 0x225870 else 0x2259e4) f z x y a b d) := by
  refine Push.single (.bCond .EQ 0xfffffffffffffe90)
    (by change nextB.mem 0x2259e0; decide) rfl rfl
    (by change instrAt rust 0x2259e0 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .EQ f then _ else _) = _
  split
  · change E s (0x2259e0 + 0xfffffffffffffe90 : W) f z x y a b d = _
    rw [show (0x2259e0 + 0xfffffffffffffe90 : W) = 0x225870 by decide]
  · rfl

theorem Q9c4 : Steps DQ packed (E s 0x2259c4 f z x y a b d)
    (E s 0x2259c8 f z x y (loc s x) b d) := by
  refine Push.single (.addSubShift .W64 .ADD (.gpr 10) (.gpr 20) (.gpr 8) .LSL 3)
    (by change DQ.mem 0x2259c4; decide) rfl rfl
    (by change instrAt packed 0x2259c4 = _; decide +kernel) trivial ?_
  change ((E s 0x2259c4 f z x y a b d).writeReg64 (.gpr 10) (AddWithCarry64 (input s) (x <<< 3) false).1).advancePC = _
  simp only [plus, put10]
  rfl

theorem Q9c8 (h : s.mem.canRead (a+0) 8 = true) (h2 : s.mem.canRead (a+0+8) 8 = true) : Steps DQ packed (E s 0x2259c8 f z x y a b d)
    (E s 0x2259cc f z (s.mem.read64 (a+0)) (s.mem.read64 (a+0+8)) a b d) := by
  refine Push.single (.ldp .W64 false (.gpr 8) (.gpr 9) (.Offset (.gpr 10) 0))
    (by change DQ.mem 0x2259c8; decide) rfl rfl
    (by change instrAt packed 0x2259c8 = _; decide +kernel) (Machine.Perm.top_canRead _ 16) ?_
  change (if (!(s.mem.canRead (a+0) 8 && s.mem.canRead (a+0+8) 8)) then _ else
    ((((E s 0x2259c8 f z x y a b d).writeReg64 (.gpr 8) (s.mem.read64 (a+0))).writeReg64
      (.gpr 9) (s.mem.read64 (a+0+8))).advancePC)) = _
  simp only [h,h2,Bool.and_self,Bool.not_true,Bool.false_eq_true,↓reduceIte,put8,put9]
  rfl

theorem Q9cc (h : s.mem.canRead (frameSlot s) 8 = true) : Steps DQ packed (E s 0x2259cc f z x y a b d)
    (E s 0x2259d0 f z x y a b (s.mem.read64 (frameSlot s))) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 13) (.UnscaledOffset (.gpr 29) 0xffffffffffffffa0))
    (by change DQ.mem 0x2259cc; decide) rfl rfl
    (by change instrAt packed 0x2259cc = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (frameSlot s) 8) then _ else ((E s 0x2259cc f z x y a b d).writeReg64 (.gpr 13) (s.mem.read64 (frameSlot s))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
  rfl

theorem Q9d0 : Steps DQ packed (E s 0x2259d0 f z x y a b d)
    (E s 0x2259d4 f (nodes s + 5) x y a b d) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 5 false)
    (by change DQ.mem 0x2259d0; decide) rfl rfl
    (by change instrAt packed 0x2259d0 = _; decide +kernel) trivial ?_
  change ((E s 0x2259d0 f z x y a b d).writeReg64 (.gpr 0) (AddWithCarry64 (nodes s) 5 false).1).advancePC = _
  simp only [plus, put0]
  rfl

theorem Q9d4 : Steps DQ packed (E s 0x2259d4 f z x y a b d)
    (E s 0x2259d8 (cmp x y) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)
    (by change DQ.mem 0x2259d4; decide) rfl rfl
    (by change instrAt packed 0x2259d4 = _; decide +kernel) trivial ?_
  rfl

theorem Q9d8 : Steps DQ packed (E s 0x2259d8 f z x y a b d)
    (E s (if ConditionHolds .CS f then 0x225870 else 0x2259dc) f z x y a b d) := by
  refine Push.single (.bCond .CS 0xfffffffffffffe98)
    (by change DQ.mem 0x2259d8; decide) rfl rfl
    (by change instrAt packed 0x2259d8 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split
  · change E s (0x2259d8 + 0xfffffffffffffe98 : W) f z x y a b d = _
    rw [show (0x2259d8 + 0xfffffffffffffe98 : W) = 0x225870 by decide]
  · rfl

theorem Q9dc : Steps DQ packed (E s 0x2259dc f z x y a b d)
    (E s 0x2259e0 f z x y (x+z) b d) := by
  refine Push.single (.addSubShift .W64 .ADD (.gpr 10) (.gpr 8) (.gpr 0) .LSL 0)
    (by change DQ.mem 0x2259dc; decide) rfl rfl
    (by change instrAt packed 0x2259dc = _; decide +kernel) trivial ?_
  change ((E s 0x2259dc f z x y a b d).writeReg64 (.gpr 10) (AddWithCarry64 x (z <<< 0) false).1).advancePC = _
  simp only [BitVec.shiftLeft_zero, plus, put10]
  rfl

theorem Q9e0 : Steps DQ packed (E s 0x2259e0 f z x y a b d)
    (E s 0x2259e4 (cmp a (limit s)) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 25) .LSL 0)
    (by change DQ.mem 0x2259e0; decide) rfl rfl
    (by change instrAt packed 0x2259e0 = _; decide +kernel) trivial ?_
  rfl

theorem Q9e4 : Steps DQ packed (E s 0x2259e4 f z x y a b d)
    (E s (if ConditionHolds .HI f then 0x225ed4 else 0x2259e8) f z x y a b d) := by
  refine Push.single (.bCond .HI 0x4f0)
    (by change DQ.mem 0x2259e4; decide) rfl rfl
    (by change instrAt packed 0x2259e4 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split <;> rfl

theorem Q9e8 (h : s.mem.canRead (loc s a) 8 = true) : Steps DQ packed (E s 0x2259e8 f z x y a b d)
    (E s 0x2259ec f z x y (s.mem.read64 (loc s a)) b d) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 10) (.RegOffset (.gpr 20) (.gpr 10) .UXTX 3))
    (by change DQ.mem 0x2259e8; decide) rfl rfl
    (by change instrAt packed 0x2259e8 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (loc s a) 8) then _ else ((E s 0x2259e8 f z x y a b d).writeReg64 (.gpr 10) (s.mem.read64 (loc s a))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put10]
  rfl

theorem Q9ec : Steps DQ packed (E s 0x2259ec f z x y a b d)
    (E s 0x2259f0 f z (x+1) y a b d) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 1 false)
    (by change DQ.mem 0x2259ec; decide) rfl rfl
    (by change instrAt packed 0x2259ec = _; decide +kernel) trivial ?_
  change ((E s 0x2259ec f z x y a b d).writeReg64 (.gpr 8) (AddWithCarry64 x 1 false).1).advancePC = _
  simp only [plus, put8]
  rfl

theorem Q9f0 : Steps DQ packed (E s 0x2259f0 f z x y a b d)
    (E s 0x2259f4 f z x y a (Pop.w32 a) d) := by
  refine Push.single (.logicalShift .W32 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0)
    (by change DQ.mem 0x2259f0; decide) rfl rfl
    (by change instrAt packed 0x2259f0 = _; decide +kernel) trivial ?_
  change ((E s 0x2259f0 f z x y a b d).writeReg64 (.gpr 11) (Pop.w32 (Pop.w32 (0#64 ||| ((((Pop.w32 a).truncate 32) <<< 0).zeroExtend 64))))).advancePC = _
  simp only [w32_mov, put11]
  rfl

theorem Q9f4 : Steps DQ packed (E s 0x2259f4 f z x y a b d)
    (E s 0x2259f8 (cmp b (nodes s)) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 27) .LSL 0)
    (by change DQ.mem 0x2259f4; decide) rfl rfl
    (by change instrAt packed 0x2259f4 = _; decide +kernel) trivial ?_
  rfl

theorem Q9f8 : Steps DQ packed (E s 0x2259f8 f z x y a b d)
    (E s (if ConditionHolds .CS f then 0x225ec0 else 0x2259fc) f z x y a b d) := by
  refine Push.single (.bCond .CS 0x4c8)
    (by change DQ.mem 0x2259f8; decide) rfl rfl
    (by change instrAt packed 0x2259f8 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem Qa58 : Steps nextQ packed (E s 0x225a58 f z x y a b d)
    (E s 0x225a5c (cmp x y) z x y a b d) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)
    (by change nextQ.mem 0x225a58; decide) rfl rfl
    (by change instrAt packed 0x225a58 = _; decide +kernel) trivial ?_
  rfl

theorem Qa5c : Steps nextQ packed (E s 0x225a5c f z x y a b d)
    (E s (if ConditionHolds .CC f then 0x2259dc else 0x225a60) f z x y a b d) := by
  refine Push.single (.bCond .CC 0xffffffffffffff80)
    (by change nextQ.mem 0x225a5c; decide) rfl rfl
    (by change instrAt packed 0x225a5c = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CC f then _ else _) = _
  split
  · change E s (0x225a5c + 0xffffffffffffff80 : W) f z x y a b d = _
    rw [show (0x225a5c + 0xffffffffffffff80 : W) = 0x2259dc by decide]
  · rfl

theorem Qa60 : Steps nextQ packed (E s 0x225a60 f z x y a b d)
    (E s 0x225870 f z x y a b d) := by
  refine Push.single (.b 0xfffffffffffffe10)
    (by change nextQ.mem 0x225a60; decide) rfl rfl
    (by change instrAt packed 0x225a60 = _; decide +kernel) trivial ?_
  change E s (0x225a60 + 0xfffffffffffffe10 : W) f z x y a b d = _
  rw [show (0x225a60 + 0xfffffffffffffe10 : W) = 0x225870 by decide]

end London.CSR
