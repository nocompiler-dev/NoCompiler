import RelaxPush
import CSREquiv
namespace London.Tables
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def DT : Dom := [(0x225850,24),(0x225924,8),(0x225948,24),(0x225a9c,4),(0x225ae4,8),(0x225b34,4)]
def rust : Code := ⟨0x225850, #[
  0xf85983a9#32, 0xaa1f03ef#32, 0x2a0803f7#32, 0x5280002a#32,
  0xf8387abf#32, 0xf8387938#32, 0xf90006d8#32, 0x14000004#32,
  0xf85903bc#32, 0xaa1503ea#32, 0xb4001095#32, 0xeb1a015f#32,
  0x54003482#32, 0xf94006c8#32, 0xf86a7ac9#32, 0xf1000d5f#32,
  0xd1000555#32, 0x54000062#32, 0x5280002a#32, 0x14000019#32,
  0x5280004c#32, 0x5280002b#32, 0xeb15019f#32, 0x540000c2#32,
  0xb240018a#32, 0xf86c7ace#32, 0xf86a7acd#32, 0xeb0e01bf#32,
  0x54000043#32, 0xaa0c03ea#32, 0xeb1a015f#32, 0x54002e22#32,
  0xf86a7acd#32, 0xeb0d013f#32, 0x54000129#32, 0xeb1a017f#32,
  0x54002e42#32, 0xd37ff94c#32, 0xf82b7acd#32, 0xaa0a03eb#32,
  0xeb15019f#32, 0x54fffda9#32, 0x14000002#32, 0xaa0b03ea#32,
  0xeb1a015f#32, 0x540031c2#32, 0x2a0803f3#32, 0xf82a7ac9#32,
  0xeb1b027f#32, 0x540030a2#32, 0xd360fd1c#32, 0xf85a03a8#32,
  0xf8737908#32, 0xeb1c011f#32, 0x54fffa41#32, 0xf85883a8#32,
  0xf100051f#32, 0x54000361#32, 0xd37ff9f4#32, 0xf85803a8#32,
  0xeb08029f#32, 0x54003522#32, 0xf85983a8#32, 0xf85783a9#32,
  0xaa1903fb#32, 0xaa0f03f9#32, 0xf8737908#32, 0xaa088268#32,
  0xf8347928#32, 0xd10103a0#32, 0x94003dba#32, 0xf85803a9#32,
  0xb2400288#32, 0xeb09011f#32, 0x54003422#32, 0x52994009#32,
  0xaa1903ef#32, 0xaa1b03f9#32, 0x72a77349#32, 0xa948d3fb#32,
  0x9b097c09#32, 0xf85783aa#32, 0x8b214129#32, 0xf8287949#32,
  0xeb17027f#32, 0x910005ef#32, 0x540006e0#32, 0x91001268#32,
  0xeb19011f#32, 0x54003128#32, 0x91001669#32, 0xeb19013f#32,
  0x54003048#32, 0xf8687a88#32, 0xf8697a89#32, 0xeb09011f#32,
  0x540000a3#32, 0x17ffffa7#32, 0x91000508#32, 0xeb09011f#32,
  0x54fff480#32, 0x9100176a#32, 0x8b0a010a#32, 0xeb19015f#32,
  0x54002728#32, 0xf86a7a8a#32, 0x2a0a03eb#32, 0xeb1b017f#32,
  0x54002602#32, 0xf85a03ad#32, 0x8b4a838a#32, 0xf86b79ac#32,
  0xeb0c015f#32, 0x54fffe22#32, 0xf85983ac#32, 0x910006b5#32,
  0xf82b79aa#32, 0xaa0a816a#32, 0xf1000abf#32, 0xf82b7993#32,
  0xaa1503eb#32, 0x54000203#32, 0xaa1503ec#32, 0xd341fd8b#32,
  0xeb1a017f#32, 0x54002022#32, 0xf86b7acd#32, 0xeb0a01bf#32,
  0x54000109#32, 0xeb1a019f#32, 0x54002022#32, 0xf1000d9f#32,
  0xf82c7acd#32, 0xaa0b03ec#32, 0x54fffea8#32, 0x14000002#32,
  0xaa0c03eb#32, 0xeb1a017f#32, 0x540023c2#32, 0xf82b7aca#32,
  0x17ffffd6#32, 0xf85903bc#32, 0xeb1b02ff#32, 0x540031a2#32,
  0xf85a03b5#32, 0x12800009#32, 0x8b170ea1#32, 0xf9400028#32,
  0xeb09011f#32, 0x54001e60#32, 0xeb1802ff#32, 0x54000061#32,
  0xa9465fe8#32, 0x14000016#32, 0xa9462fe8#32, 0xeb08017f#32,
  0x9a888168#32, 0x54002522#32, 0xf9402be9#32, 0x8b0b0d2a#32,
  0xaa2b03e9#32, 0xcb0b010b#32, 0xeb1b02ff#32, 0xf8008557#32,
  0x540023a2#32, 0xf85983ac#32, 0xf8777997#32, 0xeb1802ff#32,
  0x540000a0#32, 0xf100056b#32, 0xd1000529#32, 0x54fffee1#32,
  0x1400011a#32, 0xf94033e8#32, 0xcb0903f7#32, 0xeb0802ff#32,
  0x54002ec2#32, 0xf9402be8#32, 0xf94023e9#32, 0xf8377918#32,
  0xf94043e8#32, 0xd37ef518#32, 0xeb09011f#32, 0x54002d60#32,
  0xf94027e9#32, 0xf9400028#32]⟩
def packed : Code := ⟨0x225850, #[
  0xd3607f09#32, 0xaa1f03ef#32, 0x2a0803f7#32, 0x5280002a#32,
  0xf8387aa9#32, 0xd503201f#32, 0xf90006d8#32, 0x14000004#32,
  0xf85903bc#32, 0xaa1503ea#32, 0xb4001095#32, 0xeb1a015f#32,
  0x54003482#32, 0xf94006c8#32, 0xf86a7ac9#32, 0xd1000555#32,
  0xd280002a#32, 0xd37ef54c#32, 0xd100098b#32, 0xeb15017f#32,
  0x54000308#32, 0x8b0b0ec0#32, 0xa9400801#32, 0xeb15019f#32,
  0x54000da8#32, 0xa9411003#32, 0xeb01005f#32, 0x9a8b256b#32,
  0x9a813041#32, 0xeb03009f#32, 0x9a8c258c#32, 0x9a833083#32,
  0xeb01007f#32, 0x9a8b318b#32, 0x9a813061#32, 0xeb01013f#32,
  0x54000109#32, 0xf82a7ac1#32, 0xaa0b03ea#32, 0x17ffffea#32,
  0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0xeb1a015f#32, 0x540031c2#32, 0x2a0803f3#32, 0xf82a7ac9#32,
  0xeb1b027f#32, 0x540030a2#32, 0xd360fd1c#32, 0xf85a03a8#32,
  0xf8737908#32, 0xeb28439f#32, 0x54fffa41#32, 0xf85883a8#32,
  0xf100051f#32, 0x54000361#32, 0xd37ff9f4#32, 0xf85803a8#32,
  0xeb08029f#32, 0x54003522#32, 0xf85a03a8#32, 0xf85783a9#32,
  0xaa1903fb#32, 0xaa0f03f9#32, 0xf8737908#32, 0xb3407e68#32,
  0xf8347928#32, 0xd10103a0#32, 0x94003dba#32, 0xf85803a9#32,
  0xb2400288#32, 0xeb09011f#32, 0x54003422#32, 0x52994009#32,
  0xaa1903ef#32, 0xaa1b03f9#32, 0x72a77349#32, 0xa948d3fb#32,
  0x9b097c09#32, 0xf85783aa#32, 0x8b214129#32, 0xf8287949#32,
  0xeb17027f#32, 0x910005ef#32, 0x540006e0#32, 0x91001268#32,
  0xeb19011f#32, 0x54003128#32, 0x91001669#32, 0xeb19013f#32,
  0x54003048#32, 0x8b080e8a#32, 0xa9402548#32, 0xf85a03ad#32,
  0x91001760#32, 0xeb09011f#32, 0x54fff4c2#32, 0x8b00010a#32,
  0xeb19015f#32, 0x54002788#32, 0xf86a7a8a#32, 0x91000508#32,
  0x2a0a03eb#32, 0xeb1b017f#32, 0x54002642#32, 0xf86b79ac#32,
  0x8b4a838a#32, 0xeb2c415f#32, 0x54000282#32, 0xaa13814c#32,
  0x910006b5#32, 0xf82b79ac#32, 0xaa0a816a#32, 0xaa1503eb#32,
  0xeb1a017f#32, 0x54002662#32, 0xf100057f#32, 0x54000149#32,
  0x9100096c#32, 0xd342fd8c#32, 0xf86c7ace#32, 0xeb0a01df#32,
  0x540000a9#32, 0xf82b7ace#32, 0xaa0c03eb#32, 0xf100057f#32,
  0x54ffff08#32, 0xf82b7aca#32, 0xeb09011f#32, 0x54fffc03#32,
  0x17ffff84#32, 0xeb01005f#32, 0x9a8b256b#32, 0x9a813041#32,
  0x17ffff9b#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0xf85903bc#32, 0xeb1b02ff#32, 0x540031a2#32,
  0xf85a03b5#32, 0x12800009#32, 0x8b170ea1#32, 0xb9400028#32,
  0xeb09011f#32, 0x54001e60#32, 0xeb1802ff#32, 0x54000061#32,
  0xa9465fe8#32, 0x14000016#32, 0xa9462fe8#32, 0xeb08017f#32,
  0x9a888168#32, 0x54002522#32, 0xf9402be9#32, 0x8b0b0d2a#32,
  0xaa2b03e9#32, 0xcb0b010b#32, 0xeb1b02ff#32, 0xf8008557#32,
  0x540023a2#32, 0x8b170eac#32, 0xb9400597#32, 0xeb1802ff#32,
  0x540000a0#32, 0xf100056b#32, 0xd1000529#32, 0x54fffee1#32,
  0x1400011a#32, 0xf94033e8#32, 0xcb0903f7#32, 0xeb0802ff#32,
  0x54002ec2#32, 0xf9402be8#32, 0xf94023e9#32, 0xf8377918#32,
  0xf94043e8#32, 0xd37ef518#32, 0xeb09011f#32, 0x54002d60#32,
  0xf94027e9#32, 0xb9400028#32]⟩

def R (s : State) (pc : W) (f : PState) (m : Memory) (x y a c k u v g : W) : State :=
  {s with pc, pstate := f, mem := m, status := .Running
          regs := ⟨fun j => if j = 8 then x else if j = 9 then y else if j = 10 then a else
             if j = 12 then c else if j = 15 then k else if j = 23 then u else
             if j = 25 then v else if j = 27 then g else s.regs.read j⟩}

abbrev src (s : State) := s.regs.read 24
abbrev du (s : State) := s.regs.read 28
abbrev node (s : State) := s.regs.read 19
abbrev ptr (s : State) := s.regs.read 1
abbrev atSrc (s : State) (p : W) := p + (src s <<< 3)
abbrev atNode (s : State) (p : W) := p + (node s <<< 3)
abbrev off (s : State) (x : W) := s.regs.read 29 + x
abbrev masked (x y : W) := (x &&& ~~~(0xffffffff#64)) ||| ((y >>> 0) &&& 0xffffffff#64)

variable {s : State} {pc x y a c k u v g val : W} {m : Memory} {f : PState}

theorem put8 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 8) val = R s pc f m val y a c k u v g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 8#5 <;> simp [hw]

theorem put9 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 9) val = R s pc f m x val a c k u v g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 9#5 <;> simp [hw]

theorem put10 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 10) val = R s pc f m x y val c k u v g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 10#5 <;> simp [hw]

theorem put12 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 12) val = R s pc f m x y a val k u v g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 12#5 <;> simp [hw]

theorem put15 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 15) val = R s pc f m x y a c val u v g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 15#5 <;> simp [hw]

theorem put23 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 23) val = R s pc f m x y a c k val v g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 23#5 <;> simp [hw]

theorem put25 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 25) val = R s pc f m x y a c k u val g := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 25#5 <;> simp [hw]

theorem put27 :
    (R s pc f m x y a c k u v g).writeReg64 (.gpr 27) val = R s pc f m x y a c k u v val := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 27#5 <;> simp [hw]
theorem B850 (h : m.canRead (off s 0xffffffffffffff98) 8 = true) : Steps DT rust (R s 0x225850 f m x y a c k u v g)
    (R s 0x225854 f m x (m.read64 (off s 0xffffffffffffff98)) a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 9) (.UnscaledOffset (.gpr 29) 0xffffffffffffff98))
    (by change DT.mem 0x225850; decide) rfl rfl
    (by change instrAt rust 0x225850 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (off s 0xffffffffffffff98) 8) then _ else ((R s 0x225850 f m x y a c k u v g).writeReg64 (.gpr 9) (m.read64 (off s 0xffffffffffffff98))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put9]
  rfl

theorem B854 : Steps DT rust (R s 0x225854 f m x y a c k u v g)
    (R s 0x225858 f m x y a c 0 u v g) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 15) .xzr .xzr .LSL 0)
    (by change DT.mem 0x225854; decide) rfl rfl
    (by change instrAt rust 0x225854 = _; decide +kernel) trivial ?_
  change ((R s 0x225854 f m x y a c k u v g).writeReg64 (.gpr 15) (0 ||| ((0 : W) <<< 0))).advancePC = _
  simp only [mov,put15]
  rfl

theorem B858 : Steps DT rust (R s 0x225858 f m x y a c k u v g)
    (R s 0x22585c f m x y a c k (Pop.w32 x) v g) := by
  refine Push.single (.logicalShift .W32 .ORR (.gpr 23) .xzr (.gpr 8) .LSL 0)
    (by change DT.mem 0x225858; decide) rfl rfl
    (by change instrAt rust 0x225858 = _; decide +kernel) trivial ?_
  change ((R s 0x225858 f m x y a c k u v g).writeReg64 (.gpr 23) (Pop.w32 (Pop.w32 (0#64 ||| ((((Pop.w32 x).truncate 32) <<< 0).zeroExtend 64))))).advancePC = _
  simp only [w32_mov, put23]
  rfl

theorem B85c : Steps DT rust (R s 0x22585c f m x y a c k u v g)
    (R s 0x225860 f m x y 1 c k u v g) := by
  refine Push.single (.moveWide .W32 .MOVZ (.gpr 10) 1 0)
    (by change DT.mem 0x22585c; decide) rfl rfl
    (by change instrAt rust 0x22585c = _; decide +kernel) trivial ?_
  change ((R s 0x22585c f m x y a c k u v g).writeReg64 (.gpr 10) 1).advancePC = _
  simp only [put10]
  rfl

theorem B860 (h : m.canWrite (atSrc s (n s)) 8 = true) : Steps DT rust (R s 0x225860 f m x y a c k u v g)
    (R s 0x225864 f (m.write64 (atSrc s (n s)) 0) x y a c k u v g) := by
  refine Push.single (.str .X64 .xzr (.RegOffset (.gpr 21) (.gpr 24) .UXTX 3))
    (by change DT.mem 0x225860; decide) rfl rfl
    (by change instrAt rust 0x225860 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (atSrc s (n s)) 8) then _ else _) = _
  rw [h]; rfl

theorem B864 (h : m.canWrite (atSrc s y) 8 = true) : Steps DT rust (R s 0x225864 f m x y a c k u v g)
    (R s 0x225868 f (m.write64 (atSrc s y) (src s)) x y a c k u v g) := by
  refine Push.single (.str .X64 (.gpr 24) (.RegOffset (.gpr 9) (.gpr 24) .UXTX 3))
    (by change DT.mem 0x225864; decide) rfl rfl
    (by change instrAt rust 0x225864 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (atSrc s y) 8) then _ else _) = _
  rw [h]; rfl

theorem B924 : Steps DT rust (R s 0x225924 f m x y a c k u v g)
    (R s 0x225928 (cmp x (du s)) m x y a c k u v g) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 28) .LSL 0)
    (by change DT.mem 0x225924; decide) rfl rfl
    (by change instrAt rust 0x225924 = _; decide +kernel) trivial ?_
  rfl

theorem B928 : Steps DT rust (R s 0x225928 f m x y a c k u v g)
    (R s (if ConditionHolds .NE f then 0x225870 else 0x22592c) f m x y a c k u v g) := by
  refine Push.single (.bCond .NE 0xffffffffffffff48)
    (by change DT.mem 0x225928; decide) rfl rfl
    (by change instrAt rust 0x225928 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .NE f then _ else _) = _
  split
  · change R s (0x225928 + 0xffffffffffffff48) f m x y a c k u v g = _
    rw [show (0x225928 + 0xffffffffffffff48 : W) = 0x225870 by decide]
  · rfl

theorem B948 (h : m.canRead (off s 0xffffffffffffff98) 8 = true) : Steps DT rust (R s 0x225948 f m x y a c k u v g)
    (R s 0x22594c f m (m.read64 (off s 0xffffffffffffff98)) y a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 29) 0xffffffffffffff98))
    (by change DT.mem 0x225948; decide) rfl rfl
    (by change instrAt rust 0x225948 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (off s 0xffffffffffffff98) 8) then _ else ((R s 0x225948 f m x y a c k u v g).writeReg64 (.gpr 8) (m.read64 (off s 0xffffffffffffff98))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem B94c (h : m.canRead (off s 0xffffffffffffff78) 8 = true) : Steps DT rust (R s 0x22594c f m x y a c k u v g)
    (R s 0x225950 f m x (m.read64 (off s 0xffffffffffffff78)) a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 9) (.UnscaledOffset (.gpr 29) 0xffffffffffffff78))
    (by change DT.mem 0x22594c; decide) rfl rfl
    (by change instrAt rust 0x22594c = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (off s 0xffffffffffffff78) 8) then _ else ((R s 0x22594c f m x y a c k u v g).writeReg64 (.gpr 9) (m.read64 (off s 0xffffffffffffff78))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put9]
  rfl

theorem B950 : Steps DT rust (R s 0x225950 f m x y a c k u v g)
    (R s 0x225954 f m x y a c k u v v) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 25) .LSL 0)
    (by change DT.mem 0x225950; decide) rfl rfl
    (by change instrAt rust 0x225950 = _; decide +kernel) trivial ?_
  change ((R s 0x225950 f m x y a c k u v g).writeReg64 (.gpr 27) (0 ||| (v <<< 0))).advancePC = _
  simp only [mov, put27]
  rfl

theorem B954 : Steps DT rust (R s 0x225954 f m x y a c k u v g)
    (R s 0x225958 f m x y a c k u k g) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 15) .LSL 0)
    (by change DT.mem 0x225954; decide) rfl rfl
    (by change instrAt rust 0x225954 = _; decide +kernel) trivial ?_
  change ((R s 0x225954 f m x y a c k u v g).writeReg64 (.gpr 25) (0 ||| (k <<< 0))).advancePC = _
  simp only [mov, put25]
  rfl

theorem B958 (h : m.canRead (atNode s x) 8 = true) : Steps DT rust (R s 0x225958 f m x y a c k u v g)
    (R s 0x22595c f m (m.read64 (atNode s x)) y a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.RegOffset (.gpr 8) (.gpr 19) .UXTX 3))
    (by change DT.mem 0x225958; decide) rfl rfl
    (by change instrAt rust 0x225958 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (atNode s x) 8) then _ else ((R s 0x225958 f m x y a c k u v g).writeReg64 (.gpr 8) (m.read64 (atNode s x))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem B95c : Steps DT rust (R s 0x22595c f m x y a c k u v g)
    (R s 0x225960 f m (node s ||| (x <<< 32)) y a c k u v g) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 8) (.gpr 19) (.gpr 8) .LSL 32)
    (by change DT.mem 0x22595c; decide) rfl rfl
    (by change instrAt rust 0x22595c = _; decide +kernel) trivial ?_
  change ((R s 0x22595c f m x y a c k u v g).writeReg64 (.gpr 8) (node s ||| (x <<< 32))).advancePC = _
  simp only [put8]
  rfl

theorem Bae4 (h : m.canRead (off s 0xffffffffffffff98) 8 = true) : Steps DT rust (R s 0x225ae4 f m x y a c k u v g)
    (R s 0x225ae8 f m x y a (m.read64 (off s 0xffffffffffffff98)) k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 12) (.UnscaledOffset (.gpr 29) 0xffffffffffffff98))
    (by change DT.mem 0x225ae4; decide) rfl rfl
    (by change instrAt rust 0x225ae4 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (off s 0xffffffffffffff98) 8) then _ else ((R s 0x225ae4 f m x y a c k u v g).writeReg64 (.gpr 12) (m.read64 (off s 0xffffffffffffff98))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put12]
  rfl

theorem Bae8 (h : m.canRead (c + (u <<< 3)) 8 = true) : Steps DT rust (R s 0x225ae8 f m x y a c k u v g)
    (R s 0x225aec f m x y a c k (m.read64 (c + (u <<< 3))) v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 23) (.RegOffset (.gpr 12) (.gpr 23) .UXTX 3))
    (by change DT.mem 0x225ae8; decide) rfl rfl
    (by change instrAt rust 0x225ae8 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (c + (u <<< 3)) 8) then _ else ((R s 0x225ae8 f m x y a c k u v g).writeReg64 (.gpr 23) (m.read64 (c + (u <<< 3)))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put23]
  rfl

theorem Ba9c (h : m.canRead (ptr s+0) 8 = true) : Steps DT rust (R s 0x225a9c f m x y a c k u v g)
    (R s 0x225aa0 f m (m.read64 (ptr s+0)) y a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 1) 0))
    (by change DT.mem 0x225a9c; decide) rfl rfl
    (by change instrAt rust 0x225a9c = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (ptr s+0) 8) then _ else ((R s 0x225a9c f m x y a c k u v g).writeReg64 (.gpr 8) (m.read64 (ptr s+0))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem Bb34 (h : m.canRead (ptr s+0) 8 = true) : Steps DT rust (R s 0x225b34 f m x y a c k u v g)
    (R s 0x225b38 f m (m.read64 (ptr s+0)) y a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 1) 0))
    (by change DT.mem 0x225b34; decide) rfl rfl
    (by change instrAt rust 0x225b34 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (ptr s+0) 8) then _ else ((R s 0x225b34 f m x y a c k u v g).writeReg64 (.gpr 8) (m.read64 (ptr s+0))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem Q850 : Steps DT packed (R s 0x225850 f m x y a c k u v g)
    (R s 0x225854 f m x (src s <<< 32) a c k u v g) := by
  refine Push.single (.bitfield .W64 .UBFM (.gpr 9) (.gpr 24) 32 31)
    (by change DT.mem 0x225850; decide) rfl rfl
    (by change instrAt packed 0x225850 = _; decide +kernel) trivial ?_
  change ((R s 0x225850 f m x y a c k u v g).writeReg64 (.gpr 9) (src s <<< 32)).advancePC = _
  simp only [put9]
  rfl

theorem Q854 : Steps DT packed (R s 0x225854 f m x y a c k u v g)
    (R s 0x225858 f m x y a c 0 u v g) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 15) .xzr .xzr .LSL 0)
    (by change DT.mem 0x225854; decide) rfl rfl
    (by change instrAt packed 0x225854 = _; decide +kernel) trivial ?_
  change ((R s 0x225854 f m x y a c k u v g).writeReg64 (.gpr 15) (0 ||| ((0 : W) <<< 0))).advancePC = _
  simp only [mov,put15]
  rfl

theorem Q858 : Steps DT packed (R s 0x225858 f m x y a c k u v g)
    (R s 0x22585c f m x y a c k (Pop.w32 x) v g) := by
  refine Push.single (.logicalShift .W32 .ORR (.gpr 23) .xzr (.gpr 8) .LSL 0)
    (by change DT.mem 0x225858; decide) rfl rfl
    (by change instrAt packed 0x225858 = _; decide +kernel) trivial ?_
  change ((R s 0x225858 f m x y a c k u v g).writeReg64 (.gpr 23) (Pop.w32 (Pop.w32 (0#64 ||| ((((Pop.w32 x).truncate 32) <<< 0).zeroExtend 64))))).advancePC = _
  simp only [w32_mov, put23]
  rfl

theorem Q85c : Steps DT packed (R s 0x22585c f m x y a c k u v g)
    (R s 0x225860 f m x y 1 c k u v g) := by
  refine Push.single (.moveWide .W32 .MOVZ (.gpr 10) 1 0)
    (by change DT.mem 0x22585c; decide) rfl rfl
    (by change instrAt packed 0x22585c = _; decide +kernel) trivial ?_
  change ((R s 0x22585c f m x y a c k u v g).writeReg64 (.gpr 10) 1).advancePC = _
  simp only [put10]
  rfl

theorem Q860 (h : m.canWrite (atSrc s (n s)) 8 = true) : Steps DT packed (R s 0x225860 f m x y a c k u v g)
    (R s 0x225864 f (m.write64 (atSrc s (n s)) y) x y a c k u v g) := by
  refine Push.single (.str .X64 (.gpr 9) (.RegOffset (.gpr 21) (.gpr 24) .UXTX 3))
    (by change DT.mem 0x225860; decide) rfl rfl
    (by change instrAt packed 0x225860 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (atSrc s (n s)) 8) then _ else _) = _
  rw [h]; rfl

theorem Q864 : Steps DT packed (R s 0x225864 f m x y a c k u v g)
    (R s 0x225868 f m x y a c k u v g) := by
  refine Push.single (.nop)
    (by change DT.mem 0x225864; decide) rfl rfl
    (by change instrAt packed 0x225864 = _; decide +kernel) trivial ?_
  rfl

theorem Q924 : Steps DT packed (R s 0x225924 f m x y a c k u v g)
    (R s 0x225928 (cmp (du s) (Pop.w32 x)) m x y a c k u v g) := by
  refine Push.single (.addSubExt .W64 .SUBS .xzr (.gpr 28) (.gpr 8) .UXTW 0)
    (by change DT.mem 0x225924; decide) rfl rfl
    (by change instrAt packed 0x225924 = _; decide +kernel) trivial ?_
  rfl

theorem Q928 : Steps DT packed (R s 0x225928 f m x y a c k u v g)
    (R s (if ConditionHolds .NE f then 0x225870 else 0x22592c) f m x y a c k u v g) := by
  refine Push.single (.bCond .NE 0xffffffffffffff48)
    (by change DT.mem 0x225928; decide) rfl rfl
    (by change instrAt packed 0x225928 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .NE f then _ else _) = _
  split
  · change R s (0x225928 + 0xffffffffffffff48) f m x y a c k u v g = _
    rw [show (0x225928 + 0xffffffffffffff48 : W) = 0x225870 by decide]
  · rfl

theorem Q948 (h : m.canRead (off s 0xffffffffffffffa0) 8 = true) : Steps DT packed (R s 0x225948 f m x y a c k u v g)
    (R s 0x22594c f m (m.read64 (off s 0xffffffffffffffa0)) y a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 29) 0xffffffffffffffa0))
    (by change DT.mem 0x225948; decide) rfl rfl
    (by change instrAt packed 0x225948 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (off s 0xffffffffffffffa0) 8) then _ else ((R s 0x225948 f m x y a c k u v g).writeReg64 (.gpr 8) (m.read64 (off s 0xffffffffffffffa0))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem Q94c (h : m.canRead (off s 0xffffffffffffff78) 8 = true) : Steps DT packed (R s 0x22594c f m x y a c k u v g)
    (R s 0x225950 f m x (m.read64 (off s 0xffffffffffffff78)) a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 9) (.UnscaledOffset (.gpr 29) 0xffffffffffffff78))
    (by change DT.mem 0x22594c; decide) rfl rfl
    (by change instrAt packed 0x22594c = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (off s 0xffffffffffffff78) 8) then _ else ((R s 0x22594c f m x y a c k u v g).writeReg64 (.gpr 9) (m.read64 (off s 0xffffffffffffff78))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put9]
  rfl

theorem Q950 : Steps DT packed (R s 0x225950 f m x y a c k u v g)
    (R s 0x225954 f m x y a c k u v v) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 25) .LSL 0)
    (by change DT.mem 0x225950; decide) rfl rfl
    (by change instrAt packed 0x225950 = _; decide +kernel) trivial ?_
  change ((R s 0x225950 f m x y a c k u v g).writeReg64 (.gpr 27) (0 ||| (v <<< 0))).advancePC = _
  simp only [mov, put27]
  rfl

theorem Q954 : Steps DT packed (R s 0x225954 f m x y a c k u v g)
    (R s 0x225958 f m x y a c k u k g) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 15) .LSL 0)
    (by change DT.mem 0x225954; decide) rfl rfl
    (by change instrAt packed 0x225954 = _; decide +kernel) trivial ?_
  change ((R s 0x225954 f m x y a c k u v g).writeReg64 (.gpr 25) (0 ||| (k <<< 0))).advancePC = _
  simp only [mov, put25]
  rfl

theorem Q958 (h : m.canRead (atNode s x) 8 = true) : Steps DT packed (R s 0x225958 f m x y a c k u v g)
    (R s 0x22595c f m (m.read64 (atNode s x)) y a c k u v g) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.RegOffset (.gpr 8) (.gpr 19) .UXTX 3))
    (by change DT.mem 0x225958; decide) rfl rfl
    (by change instrAt packed 0x225958 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (atNode s x) 8) then _ else ((R s 0x225958 f m x y a c k u v g).writeReg64 (.gpr 8) (m.read64 (atNode s x))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem Q95c : Steps DT packed (R s 0x22595c f m x y a c k u v g)
    (R s 0x225960 f m (masked x (node s)) y a c k u v g) := by
  refine Push.single (.bitfield .W64 .BFM (.gpr 8) (.gpr 19) 0 31)
    (by change DT.mem 0x22595c; decide) rfl rfl
    (by change instrAt packed 0x22595c = _; decide +kernel) trivial ?_
  change ((R s 0x22595c f m x y a c k u v g).writeReg64 (.gpr 8) (masked x (node s))).advancePC = _
  simp only [put8]
  rfl

theorem Qae4 : Steps DT packed (R s 0x225ae4 f m x y a c k u v g)
    (R s 0x225ae8 f m x y a (n s + (u <<< 3)) k u v g) := by
  refine Push.single (.addSubShift .W64 .ADD (.gpr 12) (.gpr 21) (.gpr 23) .LSL 3)
    (by change DT.mem 0x225ae4; decide) rfl rfl
    (by change instrAt packed 0x225ae4 = _; decide +kernel) trivial ?_
  change ((R s 0x225ae4 f m x y a c k u v g).writeReg64 (.gpr 12) (AddWithCarry64 (n s) (u <<< 3) false).1).advancePC = _
  simp only [plus, put12]
  rfl

theorem Qae8 (h : m.canRead (c+4) 4 = true) : Steps DT packed (R s 0x225ae8 f m x y a c k u v g)
    (R s 0x225aec f m x y a c k (Pop.w32 ((m.read32 (c+4)).zeroExtend 64)) v g) := by
  refine Push.single (.ldr .W32 .W32 false (.gpr 23) (.Offset (.gpr 12) 4))
    (by change DT.mem 0x225ae8; decide) rfl rfl
    (by change instrAt packed 0x225ae8 = _; decide +kernel) (Machine.Perm.top_canRead _ 4) ?_
  change (if (!m.canRead (c+4) 4) then _ else ((R s 0x225ae8 f m x y a c k u v g).writeReg64 (.gpr 23) (Pop.w32 ((m.read32 (c+4)).zeroExtend 64))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put23]
  rfl

theorem Qa9c (h : m.canRead (ptr s+0) 4 = true) : Steps DT packed (R s 0x225a9c f m x y a c k u v g)
    (R s 0x225aa0 f m (Pop.w32 ((m.read32 (ptr s+0)).zeroExtend 64)) y a c k u v g) := by
  refine Push.single (.ldr .W32 .W32 false (.gpr 8) (.Offset (.gpr 1) 0))
    (by change DT.mem 0x225a9c; decide) rfl rfl
    (by change instrAt packed 0x225a9c = _; decide +kernel) (Machine.Perm.top_canRead _ 4) ?_
  change (if (!m.canRead (ptr s+0) 4) then _ else ((R s 0x225a9c f m x y a c k u v g).writeReg64 (.gpr 8) (Pop.w32 ((m.read32 (ptr s+0)).zeroExtend 64))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem Qb34 (h : m.canRead (ptr s+0) 4 = true) : Steps DT packed (R s 0x225b34 f m x y a c k u v g)
    (R s 0x225b38 f m (Pop.w32 ((m.read32 (ptr s+0)).zeroExtend 64)) y a c k u v g) := by
  refine Push.single (.ldr .W32 .W32 false (.gpr 8) (.Offset (.gpr 1) 0))
    (by change DT.mem 0x225b34; decide) rfl rfl
    (by change instrAt packed 0x225b34 = _; decide +kernel) (Machine.Perm.top_canRead _ 4) ?_
  change (if (!m.canRead (ptr s+0) 4) then _ else ((R s 0x225b34 f m x y a c k u v g).writeReg64 (.gpr 8) (Pop.w32 ((m.read32 (ptr s+0)).zeroExtend 64))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

end London.Tables
