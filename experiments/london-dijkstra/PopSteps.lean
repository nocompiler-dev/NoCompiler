import Select
import NoCompiler.ISA.AArch64.Rel.SoundStep
import NoCompiler.ISA.AArch64.Model.HardwareSteps
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Rel.Spec

namespace London.Pop
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
abbrev W := BitVec 64
def D : Dom := [(0x22587c,148),(0x225a64,16)]
def orig : Code := ⟨0x22587c, #[
  0xeb1a015f#32, 0x54003482#32, 0xf94006c8#32, 0xf86a7ac9#32, 0xf1000d5f#32, 0xd1000555#32,
  0x54000062#32, 0x5280002a#32, 0x14000019#32, 0x5280004c#32,
  0x5280002b#32, 0xeb15019f#32, 0x540000c2#32, 0xb240018a#32,
  0xf86c7ace#32, 0xf86a7acd#32, 0xeb0e01bf#32, 0x54000043#32,
  0xaa0c03ea#32, 0xeb1a015f#32, 0x54002e22#32, 0xf86a7acd#32,
  0xeb0d013f#32, 0x54000129#32, 0xeb1a017f#32, 0x54002e42#32,
  0xd37ff94c#32, 0xf82b7acd#32, 0xaa0a03eb#32, 0xeb15019f#32,
  0x54fffda9#32, 0x14000002#32, 0xaa0b03ea#32, 0xeb1a015f#32,
  0x540031c2#32, 0x2a0803f3#32, 0xf82a7ac9#32]⟩
def opt : Code := ⟨0x22587c, #[
  0xeb1a015f#32, 0x54003482#32, 0xf94006c8#32, 0xf86a7ac9#32, 0xd1000555#32, 0xd280002a#32,
  0xd37ef54c#32, 0xd100098b#32, 0xeb15017f#32, 0x54000308#32,
  0x8b0b0ec0#32, 0xa9400801#32, 0xeb15019f#32, 0x54000da8#32,
  0xa9411003#32, 0xeb01005f#32, 0x9a8b256b#32, 0x9a813041#32,
  0xeb03009f#32, 0x9a8c258c#32, 0x9a833083#32, 0xeb01007f#32,
  0x9a8b318b#32, 0x9a813061#32, 0xeb01013f#32, 0x54000109#32,
  0xf82a7ac1#32, 0xaa0b03ea#32, 0x17ffffea#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x00000000#32, 0xeb1a015f#32,
  0x540031c2#32, 0x2a0803f3#32, 0xf82a7ac9#32, 0xeb1b027f#32,
  0x540030a2#32, 0xd360fd1c#32, 0xf85a03a8#32, 0xf8737908#32,
  0xeb28439f#32, 0x54fffa41#32, 0xf85883a8#32, 0xf100051f#32,
  0x54000361#32, 0xd37ff9f4#32, 0xf85803a8#32, 0xeb08029f#32,
  0x54003522#32, 0xf85a03a8#32, 0xf85783a9#32, 0xaa1903fb#32,
  0xaa0f03f9#32, 0xf8737908#32, 0xb3407e68#32, 0xf8347928#32,
  0xd10103a0#32, 0x94003dba#32, 0xf85803a9#32, 0xb2400288#32,
  0xeb09011f#32, 0x54003422#32, 0x52994009#32, 0xaa1903ef#32,
  0xaa1b03f9#32, 0x72a77349#32, 0xa948d3fb#32, 0x9b097c09#32,
  0xf85783aa#32, 0x8b214129#32, 0xf8287949#32, 0xeb17027f#32,
  0x910005ef#32, 0x540006e0#32, 0x91001268#32, 0xeb19011f#32,
  0x54003128#32, 0x91001669#32, 0xeb19013f#32, 0x54003048#32,
  0x8b080e8a#32, 0xa9402548#32, 0xf85a03ad#32, 0x91001760#32,
  0xeb09011f#32, 0x54fff4c2#32, 0x8b00010a#32, 0xeb19015f#32,
  0x54002788#32, 0xf86a7a8a#32, 0x91000508#32, 0x2a0a03eb#32,
  0xeb1b017f#32, 0x54002642#32, 0xf86b79ac#32, 0x8b4a838a#32,
  0xeb2c415f#32, 0x54000282#32, 0xaa13814c#32, 0x910006b5#32,
  0xf82b79ac#32, 0xaa0a816a#32, 0xaa1503eb#32, 0xeb1a017f#32,
  0x54002662#32, 0xf100057f#32, 0x54000149#32, 0x9100096c#32,
  0xd342fd8c#32, 0xf86c7ace#32, 0xeb0a01df#32, 0x540000a9#32,
  0xf82b7ace#32, 0xaa0c03eb#32, 0xf100057f#32, 0x54ffff08#32,
  0xf82b7aca#32, 0xeb09011f#32, 0x54fffc03#32, 0x17ffff84#32,
  0xeb01005f#32, 0x9a8b256b#32, 0x9a813041#32, 0x17ffff9b#32]⟩

-- x10..14, x0..4 and x19. Other register values come from the entry state.
def S (s : State) (pc : W) (f : PState) (m : Memory) (a j c d e z p q r t u : W) : State :=
  { s with pc, pstate := f, mem := m, status := .Running
           regs := ⟨fun k => if k = 10 then a else if k = 11 then j else
             if k = 12 then c else if k = 13 then d else if k = 14 then e else
             if k = 0 then z else if k = 1 then p else if k = 2 then q else
             if k = 3 then r else if k = 4 then t else if k = 19 then u else s.regs.read k⟩ }

abbrev n (s : State) := s.regs.read 21
abbrev base (s : State) := s.regs.read 22
abbrev len (s : State) := s.regs.read 26
abbrev tail (s : State) := s.regs.read 9
def addr (s : State) (i : W) := base s + (i <<< 3)
def key (s : State) (m : Memory) (i : W) := m.read64 (addr s i)
def cmp (x y : W) := (AddWithCarry64 x (~~~(y <<< 0)) true).2
def Go (code : Code) (u v : State) : Prop :=
  ∀ Q, Exec code NoCompiler.Perm.top D Q v → Exec code NoCompiler.Perm.top D Q u

theorem Go.trans {code : Code} {u v w : State} (h : Go code u v) (k : Go code v w) :
    Go code u w := fun Q hq => h Q (k Q hq)

theorem single {code : Code} {u v : State} (i : Instr)
    (hd : D.mem u.pc) (hu : u.status = .Running) (hv : v.status = .Running)
    (hi : instrAt code u.pc = some i) (hok : InstrOk NoCompiler.Perm.top i u)
    (he : exec i u = v) : Go code u v := by
  subst v
  intro Q h
  refine Core.Reach.step ⟨hd,hu⟩ ⟨_, Step.exec hu hi hok hv⟩ ?_
  intro t ht
  rw [(Step.upstream hi hok ht).1]
  exact h

variable {s : State} {pc a j c d e z p q r t u v : W} {m : Memory} {f : PState}

theorem put10 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 10) v = S s pc f m v j c d e z p q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 10#5 <;> simp [hw]

theorem put11 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 11) v = S s pc f m a v c d e z p q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 11#5 <;> simp [hw]

theorem put12 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 12) v = S s pc f m a j v d e z p q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 12#5 <;> simp [hw]

theorem put13 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 13) v = S s pc f m a j c v e z p q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 13#5 <;> simp [hw]

theorem put14 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 14) v = S s pc f m a j c d v z p q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 14#5 <;> simp [hw]

theorem put0 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 0) v = S s pc f m a j c d e v p q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 0#5 <;> simp [hw]

theorem put1 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 1) v = S s pc f m a j c d e z v q r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 1#5 <;> simp [hw]

theorem put2 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 2) v = S s pc f m a j c d e z p v r t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 2#5 <;> simp [hw]

theorem put3 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 3) v = S s pc f m a j c d e z p q v t u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 3#5 <;> simp [hw]

theorem put4 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 4) v = S s pc f m a j c d e z p q r v u := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 4#5 <;> simp [hw]

theorem put19 :
    (S s pc f m a j c d e z p q r t u).writeReg64 (.gpr 19) v = S s pc f m a j c d e z p q r t v := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 19#5 <;> simp [hw]

theorem cs (x y : W) : ConditionHolds .CS (cmp x y) = !decide (x < y) := by
  simp only [cmp, ConditionHolds, BitVec.shiftLeft_zero]
  exact (Rel.sub_flags x y).2.2.1
theorem cc (x y : W) : ConditionHolds .CC (cmp x y) = decide (x < y) := by
  change (!ConditionHolds .CS (cmp x y)) = _
  rw [cs, Bool.not_not]
theorem ls (x y : W) : ConditionHolds .LS (cmp x y) = decide (x ≤ y) := by
  simp only [cmp, ConditionHolds, BitVec.shiftLeft_zero]
  rw [(Rel.sub_flags x y).2.2.2.2.1]
  simp [BitVec.ult, BitVec.le_def]
  cases h : decide (x.toNat ≤ y.toNat) <;> simp_all <;> omega
theorem plus (x y : W) : (AddWithCarry64 x y false).1 = x+y := Rel.awc64_add x y
theorem mov (x : W) : (0 ||| (x <<< 0)) = x := by simp

-- Single-instruction rules at the actual virtual addresses.

theorem L0 : Go orig (S s 0x2258a8 f m a j c d e z p q r t u)
    (S s 0x2258ac (cmp c (n s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
    (by change D.mem 0x2258a8; decide) rfl rfl
    (by change instrAt orig 0x2258a8 = _; decide +kernel) trivial ?_
  · rfl

theorem L1 : Go orig (S s 0x2258ac f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x2258c4 else 0x2258b0) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x18)
    (by change D.mem 0x2258ac; decide) rfl rfl
    (by change instrAt orig 0x2258ac = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CS f then _ else _) = _
    split <;> rfl

theorem L2 : Go orig (S s 0x2258b0 f m a j c d e z p q r t u)
    (S s 0x2258b4 f m (c ||| 1) j c d e z p q r t u) := by
  refine single (.logicalImm .W64 .ORR (.gpr 10) (.gpr 12) 1)
    (by change D.mem 0x2258b0; decide) rfl rfl
    (by change instrAt orig 0x2258b0 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258b0 f m a j c d e z p q r t u).writeReg64 (.gpr 10) (c ||| 1)).advancePC = _
    simp only [put10]
    rfl

theorem L3 (h : m.canRead (addr s c) 8 = true) : Go orig (S s 0x2258b4 f m a j c d e z p q r t u)
    (S s 0x2258b8 f m a j c d (key s m c) z p q r t u) := by
  refine single (.ldr .W64 .X64 false (.gpr 14) (.RegOffset (.gpr 22) (.gpr 12) .UXTX 3))
    (by change D.mem 0x2258b4; decide) rfl rfl
    (by change instrAt orig 0x2258b4 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  · change (if (!m.canRead (addr s c) 8) then _ else ((S s 0x2258b4 f m a j c d e z p q r t u).writeReg64 (.gpr 14) (key s m c)).advancePC) = _
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put14]
    rfl

theorem L4 (h : m.canRead (addr s a) 8 = true) : Go orig (S s 0x2258b8 f m a j c d e z p q r t u)
    (S s 0x2258bc f m a j c (key s m a) e z p q r t u) := by
  refine single (.ldr .W64 .X64 false (.gpr 13) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x2258b8; decide) rfl rfl
    (by change instrAt orig 0x2258b8 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  · change (if (!m.canRead (addr s a) 8) then _ else ((S s 0x2258b8 f m a j c d e z p q r t u).writeReg64 (.gpr 13) (key s m a)).advancePC) = _
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
    rfl

theorem L5 : Go orig (S s 0x2258bc f m a j c d e z p q r t u)
    (S s 0x2258c0 (cmp d e) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0)
    (by change D.mem 0x2258bc; decide) rfl rfl
    (by change instrAt orig 0x2258bc = _; decide +kernel) trivial ?_
  · rfl

theorem L6 : Go orig (S s 0x2258c0 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CC f then 0x2258c8 else 0x2258c4) f m a j c d e z p q r t u) := by
  refine single (.bCond .CC 0x8)
    (by change D.mem 0x2258c0; decide) rfl rfl
    (by change instrAt orig 0x2258c0 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CC f then _ else _) = _
    split <;> rfl

theorem L7 : Go orig (S s 0x2258c4 f m a j c d e z p q r t u)
    (S s 0x2258c8 f m c j c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 12) .LSL 0)
    (by change D.mem 0x2258c4; decide) rfl rfl
    (by change instrAt orig 0x2258c4 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258c4 f m a j c d e z p q r t u).writeReg64 (.gpr 10) (0 ||| (c <<< 0))).advancePC = _
    simp only [mov, put10]
    rfl

theorem L8 : Go orig (S s 0x2258c8 f m a j c d e z p q r t u)
    (S s 0x2258cc (cmp a (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 26) .LSL 0)
    (by change D.mem 0x2258c8; decide) rfl rfl
    (by change instrAt orig 0x2258c8 = _; decide +kernel) trivial ?_
  · rfl

theorem L9 : Go orig (S s 0x2258cc f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225e90 else 0x2258d0) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x5c4)
    (by change D.mem 0x2258cc; decide) rfl rfl
    (by change instrAt orig 0x2258cc = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CS f then _ else _) = _
    split <;> rfl

theorem L10 (h : m.canRead (addr s a) 8 = true) : Go orig (S s 0x2258d0 f m a j c d e z p q r t u)
    (S s 0x2258d4 f m a j c (key s m a) e z p q r t u) := by
  refine single (.ldr .W64 .X64 false (.gpr 13) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x2258d0; decide) rfl rfl
    (by change instrAt orig 0x2258d0 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  · change (if (!m.canRead (addr s a) 8) then _ else ((S s 0x2258d0 f m a j c d e z p q r t u).writeReg64 (.gpr 13) (key s m a)).advancePC) = _
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
    rfl

theorem L11 : Go orig (S s 0x2258d4 f m a j c d e z p q r t u)
    (S s 0x2258d8 (cmp (tail s) d) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 13) .LSL 0)
    (by change D.mem 0x2258d4; decide) rfl rfl
    (by change instrAt orig 0x2258d4 = _; decide +kernel) trivial ?_
  · rfl

theorem L12 : Go orig (S s 0x2258d8 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .LS f then 0x2258fc else 0x2258dc) f m a j c d e z p q r t u) := by
  refine single (.bCond .LS 0x24)
    (by change D.mem 0x2258d8; decide) rfl rfl
    (by change instrAt orig 0x2258d8 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .LS f then _ else _) = _
    split <;> rfl

theorem L13 : Go orig (S s 0x2258dc f m a j c d e z p q r t u)
    (S s 0x2258e0 (cmp j (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0)
    (by change D.mem 0x2258dc; decide) rfl rfl
    (by change instrAt orig 0x2258dc = _; decide +kernel) trivial ?_
  · rfl

theorem L14 : Go orig (S s 0x2258e0 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225ea8 else 0x2258e4) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x5c8)
    (by change D.mem 0x2258e0; decide) rfl rfl
    (by change instrAt orig 0x2258e0 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CS f then _ else _) = _
    split <;> rfl

theorem L15 : Go orig (S s 0x2258e4 f m a j c d e z p q r t u)
    (S s 0x2258e8 f m a j (a <<< 1) d e z p q r t u) := by
  refine single (.bitfield .W64 .UBFM (.gpr 12) (.gpr 10) 63 62)
    (by change D.mem 0x2258e4; decide) rfl rfl
    (by change instrAt orig 0x2258e4 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258e4 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (a <<< 1)).advancePC = _
    simp only [put12]
    rfl

theorem L16 (h : m.canWrite (addr s j) 8 = true) : Go orig (S s 0x2258e8 f m a j c d e z p q r t u)
    (S s 0x2258ec f (m.write64 (addr s j) d) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 13) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change D.mem 0x2258e8; decide) rfl rfl
    (by change instrAt orig 0x2258e8 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  · change (if (!m.canWrite (addr s j) 8) then _ else _) = _
    rw [h]; rfl

theorem L17 : Go orig (S s 0x2258ec f m a j c d e z p q r t u)
    (S s 0x2258f0 f m a a c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0)
    (by change D.mem 0x2258ec; decide) rfl rfl
    (by change instrAt orig 0x2258ec = _; decide +kernel) trivial ?_
  · change ((S s 0x2258ec f m a j c d e z p q r t u).writeReg64 (.gpr 11) (0 ||| (a <<< 0))).advancePC = _
    simp only [mov, put11]
    rfl

theorem L18 : Go orig (S s 0x2258f0 f m a j c d e z p q r t u)
    (S s 0x2258f4 (cmp c (n s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
    (by change D.mem 0x2258f0; decide) rfl rfl
    (by change instrAt orig 0x2258f0 = _; decide +kernel) trivial ?_
  · rfl

theorem L19 : Go orig (S s 0x2258f4 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .LS f then 0x2258a8 else 0x2258f8) f m a j c d e z p q r t u) := by
  refine single (.bCond .LS 0xffffffffffffffb4)
    (by change D.mem 0x2258f4; decide) rfl rfl
    (by change instrAt orig 0x2258f4 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .LS f then _ else _) = _
    split
    · change S s (0x2258f4 + 0xffffffffffffffb4) f m a j c d e z p q r t u = _
      rw [show (0x2258f4 + 0xffffffffffffffb4 : W) = 0x2258a8 by decide]
    · rfl

theorem L20 : Go orig (S s 0x2258f8 f m a j c d e z p q r t u)
    (S s 0x225900 f m a j c d e z p q r t u) := by
  refine single (.b 0x8)
    (by change D.mem 0x2258f8; decide) rfl rfl
    (by change instrAt orig 0x2258f8 = _; decide +kernel) trivial ?_
  · rfl

theorem L21 : Go orig (S s 0x2258fc f m a j c d e z p q r t u)
    (S s 0x225900 f m j j c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0)
    (by change D.mem 0x2258fc; decide) rfl rfl
    (by change instrAt orig 0x2258fc = _; decide +kernel) trivial ?_
  · change ((S s 0x2258fc f m a j c d e z p q r t u).writeReg64 (.gpr 10) (0 ||| (j <<< 0))).advancePC = _
    simp only [mov, put10]
    rfl

theorem Q894 : Go opt (S s 0x225894 f m a j c d e z p q r t u)
    (S s 0x225898 f m a j (a <<< 2) d e z p q r t u) := by
  refine single (.bitfield .W64 .UBFM (.gpr 12) (.gpr 10) 62 61)
    (by change D.mem 0x225894; decide) rfl rfl
    (by change instrAt opt 0x225894 = _; decide +kernel) trivial ?_
  change ((S s 0x225894 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (a <<< 2)).advancePC = _
  simp only [put12]
  rfl

theorem Q898 : Go opt (S s 0x225898 f m a j c d e z p q r t u)
    (S s 0x22589c f m a (c - 2) c d e z p q r t u) := by
  refine single (.addSubImm .W64 .SUB (.gpr 11) (.gpr 12) 2 false)
    (by change D.mem 0x225898; decide) rfl rfl
    (by change instrAt opt 0x225898 = _; decide +kernel) trivial ?_
  change ((S s 0x225898 f m a j c d e z p q r t u).writeReg64 (.gpr 11) (AddWithCarry64 c (~~~2) true).1).advancePC = _
  simp only [Rel.awc64_sub, put11]
  rfl

theorem Q89c : Go opt (S s 0x22589c f m a j c d e z p q r t u)
    (S s 0x2258a0 (cmp j (n s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 21) .LSL 0)
    (by change D.mem 0x22589c; decide) rfl rfl
    (by change instrAt opt 0x22589c = _; decide +kernel) trivial ?_
  rfl

theorem Q8a0 : Go opt (S s 0x2258a0 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .HI f then 0x225900 else 0x2258a4) f m a j c d e z p q r t u) := by
  refine single (.bCond .HI 0x60)
    (by change D.mem 0x2258a0; decide) rfl rfl
    (by change instrAt opt 0x2258a0 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split <;> rfl

theorem Q8a4 : Go opt (S s 0x2258a4 f m a j c d e z p q r t u)
    (S s 0x2258a8 f m a j c d e (addr s j) p q r t u) := by
  refine single (.addSubShift .W64 .ADD (.gpr 0) (.gpr 22) (.gpr 11) .LSL 3)
    (by change D.mem 0x2258a4; decide) rfl rfl
    (by change instrAt opt 0x2258a4 = _; decide +kernel) trivial ?_
  change ((S s 0x2258a4 f m a j c d e z p q r t u).writeReg64 (.gpr 0) (AddWithCarry64 (base s) (j <<< 3) false).1).advancePC = _
  simp only [plus, put0]
  rfl

theorem Q8a8 (h : m.canRead (z+0) 8 = true) (h2 : m.canRead ((z+0)+8) 8 = true) : Go opt (S s 0x2258a8 f m a j c d e z p q r t u)
    (S s 0x2258ac f m a j c d e z (m.read64 (z+0)) (m.read64 ((z+0)+8)) r t u) := by
  refine single (.ldp .W64 false (.gpr 1) (.gpr 2) (.Offset (.gpr 0) 0))
    (by change D.mem 0x2258a8; decide) rfl rfl
    (by change instrAt opt 0x2258a8 = _; decide +kernel) (Machine.Perm.top_canRead _ 16) ?_
  change (if (!(m.canRead (z+0) 8 && m.canRead ((z+0)+8) 8)) then _ else
    ((((S s 0x2258a8 f m a j c d e z p q r t u).writeReg64 (.gpr 1) (m.read64 (z+0))).writeReg64
      (.gpr 2) (m.read64 ((z+0)+8))).advancePC)) = _
  simp only [h,h2,Bool.and_self,Bool.not_true,Bool.false_eq_true,↓reduceIte,put1,put2]
  rfl

theorem Q8ac : Go opt (S s 0x2258ac f m a j c d e z p q r t u)
    (S s 0x2258b0 (cmp c (n s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
    (by change D.mem 0x2258ac; decide) rfl rfl
    (by change instrAt opt 0x2258ac = _; decide +kernel) trivial ?_
  rfl

theorem Q8b0 : Go opt (S s 0x2258b0 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .HI f then 0x225a64 else 0x2258b4) f m a j c d e z p q r t u) := by
  refine single (.bCond .HI 0x1b4)
    (by change D.mem 0x2258b0; decide) rfl rfl
    (by change instrAt opt 0x2258b0 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split <;> rfl

theorem Q8b4 (h : m.canRead (z+16) 8 = true) (h2 : m.canRead ((z+16)+8) 8 = true) : Go opt (S s 0x2258b4 f m a j c d e z p q r t u)
    (S s 0x2258b8 f m a j c d e z p q (m.read64 (z+16)) (m.read64 ((z+16)+8)) u) := by
  refine single (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset (.gpr 0) 16))
    (by change D.mem 0x2258b4; decide) rfl rfl
    (by change instrAt opt 0x2258b4 = _; decide +kernel) (Machine.Perm.top_canRead _ 16) ?_
  change (if (!(m.canRead (z+16) 8 && m.canRead ((z+16)+8) 8)) then _ else
    ((((S s 0x2258b4 f m a j c d e z p q r t u).writeReg64 (.gpr 3) (m.read64 (z+16))).writeReg64
      (.gpr 4) (m.read64 ((z+16)+8))).advancePC)) = _
  simp only [h,h2,Bool.and_self,Bool.not_true,Bool.false_eq_true,↓reduceIte,put3,put4]
  rfl

theorem Q8b8 : Go opt (S s 0x2258b8 f m a j c d e z p q r t u)
    (S s 0x2258bc (cmp q p) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 1) .LSL 0)
    (by change D.mem 0x2258b8; decide) rfl rfl
    (by change instrAt opt 0x2258b8 = _; decide +kernel) trivial ?_
  rfl

theorem Q8bc : Go opt (S s 0x2258bc f m a j c d e z p q r t u)
    (S s 0x2258c0 f m a (if ConditionHolds .CS f then j else j+1) c d e z p q r t u) := by
  refine single (.condSelect .W64 .CSINC (.gpr 11) (.gpr 11) (.gpr 11) .CS)
    (by change D.mem 0x2258bc; decide) rfl rfl
    (by change instrAt opt 0x2258bc = _; decide +kernel) trivial ?_
  change ((S s 0x2258bc f m a j c d e z p q r t u).writeReg64 (.gpr 11) (if ConditionHolds .CS f then j else j+1)).advancePC = _
  simp only [put11]
  rfl

theorem Q8c0 : Go opt (S s 0x2258c0 f m a j c d e z p q r t u)
    (S s 0x2258c4 f m a j c d e z (if ConditionHolds .CC f then q else p) q r t u) := by
  refine single (.condSelect .W64 .CSEL (.gpr 1) (.gpr 2) (.gpr 1) .CC)
    (by change D.mem 0x2258c0; decide) rfl rfl
    (by change instrAt opt 0x2258c0 = _; decide +kernel) trivial ?_
  change ((S s 0x2258c0 f m a j c d e z p q r t u).writeReg64 (.gpr 1) (if ConditionHolds .CC f then q else p)).advancePC = _
  simp only [put1]
  rfl

theorem Q8c4 : Go opt (S s 0x2258c4 f m a j c d e z p q r t u)
    (S s 0x2258c8 (cmp t r) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0)
    (by change D.mem 0x2258c4; decide) rfl rfl
    (by change instrAt opt 0x2258c4 = _; decide +kernel) trivial ?_
  rfl

theorem Q8c8 : Go opt (S s 0x2258c8 f m a j c d e z p q r t u)
    (S s 0x2258cc f m a j (if ConditionHolds .CS f then c else c+1) d e z p q r t u) := by
  refine single (.condSelect .W64 .CSINC (.gpr 12) (.gpr 12) (.gpr 12) .CS)
    (by change D.mem 0x2258c8; decide) rfl rfl
    (by change instrAt opt 0x2258c8 = _; decide +kernel) trivial ?_
  change ((S s 0x2258c8 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (if ConditionHolds .CS f then c else c+1)).advancePC = _
  simp only [put12]
  rfl

theorem Q8cc : Go opt (S s 0x2258cc f m a j c d e z p q r t u)
    (S s 0x2258d0 f m a j c d e z p q (if ConditionHolds .CC f then t else r) t u) := by
  refine single (.condSelect .W64 .CSEL (.gpr 3) (.gpr 4) (.gpr 3) .CC)
    (by change D.mem 0x2258cc; decide) rfl rfl
    (by change instrAt opt 0x2258cc = _; decide +kernel) trivial ?_
  change ((S s 0x2258cc f m a j c d e z p q r t u).writeReg64 (.gpr 3) (if ConditionHolds .CC f then t else r)).advancePC = _
  simp only [put3]
  rfl

theorem Q8d0 : Go opt (S s 0x2258d0 f m a j c d e z p q r t u)
    (S s 0x2258d4 (cmp r p) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 1) .LSL 0)
    (by change D.mem 0x2258d0; decide) rfl rfl
    (by change instrAt opt 0x2258d0 = _; decide +kernel) trivial ?_
  rfl

theorem Q8d4 : Go opt (S s 0x2258d4 f m a j c d e z p q r t u)
    (S s 0x2258d8 f m a (if ConditionHolds .CC f then c else j) c d e z p q r t u) := by
  refine single (.condSelect .W64 .CSEL (.gpr 11) (.gpr 12) (.gpr 11) .CC)
    (by change D.mem 0x2258d4; decide) rfl rfl
    (by change instrAt opt 0x2258d4 = _; decide +kernel) trivial ?_
  change ((S s 0x2258d4 f m a j c d e z p q r t u).writeReg64 (.gpr 11) (if ConditionHolds .CC f then c else j)).advancePC = _
  simp only [put11]
  rfl

theorem Q8d8 : Go opt (S s 0x2258d8 f m a j c d e z p q r t u)
    (S s 0x2258dc f m a j c d e z (if ConditionHolds .CC f then r else p) q r t u) := by
  refine single (.condSelect .W64 .CSEL (.gpr 1) (.gpr 3) (.gpr 1) .CC)
    (by change D.mem 0x2258d8; decide) rfl rfl
    (by change instrAt opt 0x2258d8 = _; decide +kernel) trivial ?_
  change ((S s 0x2258d8 f m a j c d e z p q r t u).writeReg64 (.gpr 1) (if ConditionHolds .CC f then r else p)).advancePC = _
  simp only [put1]
  rfl

theorem Qa64 : Go opt (S s 0x225a64 f m a j c d e z p q r t u)
    (S s 0x225a68 (cmp q p) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 1) .LSL 0)
    (by change D.mem 0x225a64; decide) rfl rfl
    (by change instrAt opt 0x225a64 = _; decide +kernel) trivial ?_
  rfl

theorem Qa68 : Go opt (S s 0x225a68 f m a j c d e z p q r t u)
    (S s 0x225a6c f m a (if ConditionHolds .CS f then j else j+1) c d e z p q r t u) := by
  refine single (.condSelect .W64 .CSINC (.gpr 11) (.gpr 11) (.gpr 11) .CS)
    (by change D.mem 0x225a68; decide) rfl rfl
    (by change instrAt opt 0x225a68 = _; decide +kernel) trivial ?_
  change ((S s 0x225a68 f m a j c d e z p q r t u).writeReg64 (.gpr 11) (if ConditionHolds .CS f then j else j+1)).advancePC = _
  simp only [put11]
  rfl

theorem Qa6c : Go opt (S s 0x225a6c f m a j c d e z p q r t u)
    (S s 0x225a70 f m a j c d e z (if ConditionHolds .CC f then q else p) q r t u) := by
  refine single (.condSelect .W64 .CSEL (.gpr 1) (.gpr 2) (.gpr 1) .CC)
    (by change D.mem 0x225a6c; decide) rfl rfl
    (by change instrAt opt 0x225a6c = _; decide +kernel) trivial ?_
  change ((S s 0x225a6c f m a j c d e z p q r t u).writeReg64 (.gpr 1) (if ConditionHolds .CC f then q else p)).advancePC = _
  simp only [put1]
  rfl

theorem Q8dc : Go opt (S s 0x2258dc f m a j c d e z p q r t u)
    (S s 0x2258e0 (cmp (tail s) p) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0)
    (by change D.mem 0x2258dc; decide) rfl rfl
    (by change instrAt opt 0x2258dc = _; decide +kernel) trivial ?_
  rfl

theorem Q8e0 : Go opt (S s 0x2258e0 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .LS f then 0x225900 else 0x2258e4) f m a j c d e z p q r t u) := by
  refine single (.bCond .LS 0x20)
    (by change D.mem 0x2258e0; decide) rfl rfl
    (by change instrAt opt 0x2258e0 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .LS f then _ else _) = _
  split <;> rfl

theorem Q8e4 (h : m.canWrite (addr s a) 8 = true) : Go opt (S s 0x2258e4 f m a j c d e z p q r t u)
    (S s 0x2258e8 f (m.write64 (addr s a) p) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 1) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x2258e4; decide) rfl rfl
    (by change instrAt opt 0x2258e4 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s a) 8) then _ else _) = _
  rw [h]; rfl

theorem Q8e8 : Go opt (S s 0x2258e8 f m a j c d e z p q r t u)
    (S s 0x2258ec f m j j c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0)
    (by change D.mem 0x2258e8; decide) rfl rfl
    (by change instrAt opt 0x2258e8 = _; decide +kernel) trivial ?_
  change ((S s 0x2258e8 f m a j c d e z p q r t u).writeReg64 (.gpr 10) (0 ||| (j <<< 0))).advancePC = _
  simp only [mov, put10]
  rfl

theorem Q8ec : Go opt (S s 0x2258ec f m a j c d e z p q r t u)
    (S s 0x225894 f m a j c d e z p q r t u) := by
  refine single (.b 0xffffffffffffffa8)
    (by change D.mem 0x2258ec; decide) rfl rfl
    (by change instrAt opt 0x2258ec = _; decide +kernel) trivial ?_
  change S s (0x2258ec + 0xffffffffffffffa8) f m a j c d e z p q r t u = _
  rw [show (0x2258ec + 0xffffffffffffffa8 : W) = 0x225894 by decide]

theorem Qa70 : Go opt (S s 0x225a70 f m a j c d e z p q r t u)
    (S s 0x2258dc f m a j c d e z p q r t u) := by
  refine single (.b 0xfffffffffffffe6c)
    (by change D.mem 0x225a70; decide) rfl rfl
    (by change instrAt opt 0x225a70 = _; decide +kernel) trivial ?_
  change S s (0x225a70 + 0xfffffffffffffe6c) f m a j c d e z p q r t u = _
  rw [show (0x225a70 + 0xfffffffffffffe6c : W) = 0x2258dc by decide]

theorem B900 : Go orig (S s 0x225900 f m a j c d e z p q r t u)
    (S s 0x225904 (cmp a (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 26) .LSL 0)
    (by change D.mem 0x225900; decide) rfl rfl
    (by change instrAt orig 0x225900 = _; decide +kernel) trivial ?_
  rfl

theorem B904 : Go orig (S s 0x225904 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225f3c else 0x225908) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x638)
    (by change D.mem 0x225904; decide) rfl rfl
    (by change instrAt orig 0x225904 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

def w32 (x : W) := (x.truncate 32).zeroExtend 64
theorem w32_mov (x : W) : w32 (w32 (0#64 ||| (((w32 x).truncate 32 <<< 0).zeroExtend 64))) = w32 x := by
  simp [w32, BitVec.truncate, BitVec.zeroExtend]

theorem B908 : Go orig (S s 0x225908 f m a j c d e z p q r t u)
    (S s 0x22590c f m a j c d e z p q r t (((s.regs.read 8).truncate 32).zeroExtend 64)) := by
  refine single (.logicalShift .W32 .ORR (.gpr 19) .xzr (.gpr 8) .LSL 0)
    (by change D.mem 0x225908; decide) rfl rfl
    (by change instrAt orig 0x225908 = _; decide +kernel) trivial ?_
  change ((S s 0x225908 f m a j c d e z p q r t u).writeReg64 (.gpr 19) (w32 (w32 (0#64 ||| ((((w32 (s.regs.read 8)).truncate 32) <<< 0).zeroExtend 64))))).advancePC = _
  rw [w32_mov, put19]
  rfl

theorem B90c (h : m.canWrite (addr s a) 8 = true) : Go orig (S s 0x22590c f m a j c d e z p q r t u)
    (S s 0x225910 f (m.write64 (addr s a) (tail s)) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 9) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x22590c; decide) rfl rfl
    (by change instrAt orig 0x22590c = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s a) 8) then _ else _) = _
  rw [h]; rfl

theorem Q900 : Go opt (S s 0x225900 f m a j c d e z p q r t u)
    (S s 0x225904 (cmp a (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 26) .LSL 0)
    (by change D.mem 0x225900; decide) rfl rfl
    (by change instrAt opt 0x225900 = _; decide +kernel) trivial ?_
  rfl

theorem Q904 : Go opt (S s 0x225904 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225f3c else 0x225908) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x638)
    (by change D.mem 0x225904; decide) rfl rfl
    (by change instrAt opt 0x225904 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem Q908 : Go opt (S s 0x225908 f m a j c d e z p q r t u)
    (S s 0x22590c f m a j c d e z p q r t (((s.regs.read 8).truncate 32).zeroExtend 64)) := by
  refine single (.logicalShift .W32 .ORR (.gpr 19) .xzr (.gpr 8) .LSL 0)
    (by change D.mem 0x225908; decide) rfl rfl
    (by change instrAt opt 0x225908 = _; decide +kernel) trivial ?_
  change ((S s 0x225908 f m a j c d e z p q r t u).writeReg64 (.gpr 19) (w32 (w32 (0#64 ||| ((((w32 (s.regs.read 8)).truncate 32) <<< 0).zeroExtend 64))))).advancePC = _
  rw [w32_mov, put19]
  rfl

theorem Q90c (h : m.canWrite (addr s a) 8 = true) : Go opt (S s 0x22590c f m a j c d e z p q r t u)
    (S s 0x225910 f (m.write64 (addr s a) (tail s)) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 9) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x22590c; decide) rfl rfl
    (by change instrAt opt 0x22590c = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s a) 8) then _ else _) = _
  rw [h]; rfl

end London.Pop
