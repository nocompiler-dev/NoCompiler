import NoCompiler.ISA.AArch64.Rel.SoundStep
import NoCompiler.ISA.AArch64.Model.HardwareSteps
import NoCompiler.ISA.AArch64.Ext.Lemmas
import NoCompiler.ISA.AArch64.Rel.Spec

namespace London
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
abbrev W := BitVec 64
def D : Dom := [(0x2258a8,88)]
def orig : Code := ⟨0x2258a8, #[0xeb15019f#32, 0x540000c2#32, 0xb240018a#32, 0xf86c7ace#32, 0xf86a7acd#32, 0xeb0e01bf#32, 0x54000043#32, 0xaa0c03ea#32, 0xeb1a015f#32, 0x54002e22#32, 0xf86a7acd#32, 0xeb0d013f#32, 0x54000129#32, 0xeb1a017f#32, 0x54002e42#32, 0xd37ff94c#32, 0xf82b7acd#32, 0xaa0a03eb#32, 0xeb15019f#32, 0x54fffda9#32, 0x14000002#32, 0xaa0b03ea#32]⟩
def opt : Code := ⟨0x2258a8, #[0x8b0c0eca#32, 0xa940354e#32, 0x9100058a#32, 0xeb0e01bf#32, 0x9a8c314a#32, 0x9a8e31ad#32, 0xeb0d013f#32, 0x540000e9#32, 0xf82b7acd#32, 0xaa0a03eb#32, 0xd37ff94c#32, 0xeb15019f#32, 0x54fffe89#32, 0x14000009#32, 0xaa0b03ea#32, 0x14000007#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32]⟩

-- The only registers the region writes are x10..x14 and NZCV.
def S (s : State) (pc : W) (f : PState) (m : Memory) (a j c d e : W) : State :=
  { s with pc, pstate := f, mem := m, status := .Running
           regs := ⟨fun r => if r = 10 then a else if r = 11 then j else
             if r = 12 then c else if r = 13 then d else if r = 14 then e else s.regs.read r⟩ }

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

variable {s : State} {pc a j c d e v : W} {m : Memory} {f : PState}

theorem put10 :
    (S s pc f m a j c d e).writeReg64 (.gpr 10) v = S s pc f m v j c d e := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put11 :
    (S s pc f m a j c d e).writeReg64 (.gpr 11) v = S s pc f m a v c d e := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put12 :
    (S s pc f m a j c d e).writeReg64 (.gpr 12) v = S s pc f m a j v d e := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put13 :
    (S s pc f m a j c d e).writeReg64 (.gpr 13) v = S s pc f m a j c v e := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all

theorem put14 :
    (S s pc f m a j c d e).writeReg64 (.gpr 14) v = S s pc f m a j c d v := by
  simp only [State.writeReg64, S, RegFile.write]
  simp
  <;> funext r <;> split <;> simp_all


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

theorem L0 : Go orig (S s 0x2258a8 f m a j c d e)
    (S s 0x2258ac (cmp c (n s)) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
    (by change D.mem 0x2258a8; decide) rfl rfl
    (by change instrAt orig 0x2258a8 = _; decide +kernel) trivial ?_
  · rfl

theorem L1 : Go orig (S s 0x2258ac f m a j c d e)
    (S s (if ConditionHolds .CS f then 0x2258c4 else 0x2258b0) f m a j c d e) := by
  refine single (.bCond .CS 0x18)
    (by change D.mem 0x2258ac; decide) rfl rfl
    (by change instrAt orig 0x2258ac = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CS f then _ else _) = _
    split <;> rfl

theorem L2 : Go orig (S s 0x2258b0 f m a j c d e)
    (S s 0x2258b4 f m (c ||| 1) j c d e) := by
  refine single (.logicalImm .W64 .ORR (.gpr 10) (.gpr 12) 1)
    (by change D.mem 0x2258b0; decide) rfl rfl
    (by change instrAt orig 0x2258b0 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258b0 f m a j c d e).writeReg64 (.gpr 10) (c ||| 1)).advancePC = _
    simp only [put10]
    rfl

theorem L3 (h : m.canRead (addr s c) 8 = true) : Go orig (S s 0x2258b4 f m a j c d e)
    (S s 0x2258b8 f m a j c d (key s m c)) := by
  refine single (.ldr .W64 .X64 false (.gpr 14) (.RegOffset (.gpr 22) (.gpr 12) .UXTX 3))
    (by change D.mem 0x2258b4; decide) rfl rfl
    (by change instrAt orig 0x2258b4 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  · change (if (!m.canRead (addr s c) 8) then _ else ((S s 0x2258b4 f m a j c d e).writeReg64 (.gpr 14) (key s m c)).advancePC) = _
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put14]
    rfl

theorem L4 (h : m.canRead (addr s a) 8 = true) : Go orig (S s 0x2258b8 f m a j c d e)
    (S s 0x2258bc f m a j c (key s m a) e) := by
  refine single (.ldr .W64 .X64 false (.gpr 13) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x2258b8; decide) rfl rfl
    (by change instrAt orig 0x2258b8 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  · change (if (!m.canRead (addr s a) 8) then _ else ((S s 0x2258b8 f m a j c d e).writeReg64 (.gpr 13) (key s m a)).advancePC) = _
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
    rfl

theorem L5 : Go orig (S s 0x2258bc f m a j c d e)
    (S s 0x2258c0 (cmp d e) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0)
    (by change D.mem 0x2258bc; decide) rfl rfl
    (by change instrAt orig 0x2258bc = _; decide +kernel) trivial ?_
  · rfl

theorem L6 : Go orig (S s 0x2258c0 f m a j c d e)
    (S s (if ConditionHolds .CC f then 0x2258c8 else 0x2258c4) f m a j c d e) := by
  refine single (.bCond .CC 0x8)
    (by change D.mem 0x2258c0; decide) rfl rfl
    (by change instrAt orig 0x2258c0 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CC f then _ else _) = _
    split <;> rfl

theorem L7 : Go orig (S s 0x2258c4 f m a j c d e)
    (S s 0x2258c8 f m c j c d e) := by
  refine single (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 12) .LSL 0)
    (by change D.mem 0x2258c4; decide) rfl rfl
    (by change instrAt orig 0x2258c4 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258c4 f m a j c d e).writeReg64 (.gpr 10) (0 ||| (c <<< 0))).advancePC = _
    simp only [mov, put10]
    rfl

theorem L8 : Go orig (S s 0x2258c8 f m a j c d e)
    (S s 0x2258cc (cmp a (len s)) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 26) .LSL 0)
    (by change D.mem 0x2258c8; decide) rfl rfl
    (by change instrAt orig 0x2258c8 = _; decide +kernel) trivial ?_
  · rfl

theorem L9 : Go orig (S s 0x2258cc f m a j c d e)
    (S s (if ConditionHolds .CS f then 0x225e90 else 0x2258d0) f m a j c d e) := by
  refine single (.bCond .CS 0x5c4)
    (by change D.mem 0x2258cc; decide) rfl rfl
    (by change instrAt orig 0x2258cc = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CS f then _ else _) = _
    split <;> rfl

theorem L10 (h : m.canRead (addr s a) 8 = true) : Go orig (S s 0x2258d0 f m a j c d e)
    (S s 0x2258d4 f m a j c (key s m a) e) := by
  refine single (.ldr .W64 .X64 false (.gpr 13) (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))
    (by change D.mem 0x2258d0; decide) rfl rfl
    (by change instrAt orig 0x2258d0 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  · change (if (!m.canRead (addr s a) 8) then _ else ((S s 0x2258d0 f m a j c d e).writeReg64 (.gpr 13) (key s m a)).advancePC) = _
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
    rfl

theorem L11 : Go orig (S s 0x2258d4 f m a j c d e)
    (S s 0x2258d8 (cmp (tail s) d) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 13) .LSL 0)
    (by change D.mem 0x2258d4; decide) rfl rfl
    (by change instrAt orig 0x2258d4 = _; decide +kernel) trivial ?_
  · rfl

theorem L12 : Go orig (S s 0x2258d8 f m a j c d e)
    (S s (if ConditionHolds .LS f then 0x2258fc else 0x2258dc) f m a j c d e) := by
  refine single (.bCond .LS 0x24)
    (by change D.mem 0x2258d8; decide) rfl rfl
    (by change instrAt orig 0x2258d8 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .LS f then _ else _) = _
    split <;> rfl

theorem L13 : Go orig (S s 0x2258dc f m a j c d e)
    (S s 0x2258e0 (cmp j (len s)) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0)
    (by change D.mem 0x2258dc; decide) rfl rfl
    (by change instrAt orig 0x2258dc = _; decide +kernel) trivial ?_
  · rfl

theorem L14 : Go orig (S s 0x2258e0 f m a j c d e)
    (S s (if ConditionHolds .CS f then 0x225ea8 else 0x2258e4) f m a j c d e) := by
  refine single (.bCond .CS 0x5c8)
    (by change D.mem 0x2258e0; decide) rfl rfl
    (by change instrAt orig 0x2258e0 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .CS f then _ else _) = _
    split <;> rfl

theorem L15 : Go orig (S s 0x2258e4 f m a j c d e)
    (S s 0x2258e8 f m a j (a <<< 1) d e) := by
  refine single (.bitfield .W64 .UBFM (.gpr 12) (.gpr 10) 63 62)
    (by change D.mem 0x2258e4; decide) rfl rfl
    (by change instrAt orig 0x2258e4 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258e4 f m a j c d e).writeReg64 (.gpr 12) (a <<< 1)).advancePC = _
    simp only [put12]
    rfl

theorem L16 (h : m.canWrite (addr s j) 8 = true) : Go orig (S s 0x2258e8 f m a j c d e)
    (S s 0x2258ec f (m.write64 (addr s j) d) a j c d e) := by
  refine single (.str .X64 (.gpr 13) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change D.mem 0x2258e8; decide) rfl rfl
    (by change instrAt orig 0x2258e8 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  · change (if (!m.canWrite (addr s j) 8) then _ else _) = _
    rw [h]; rfl

theorem L17 : Go orig (S s 0x2258ec f m a j c d e)
    (S s 0x2258f0 f m a a c d e) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0)
    (by change D.mem 0x2258ec; decide) rfl rfl
    (by change instrAt orig 0x2258ec = _; decide +kernel) trivial ?_
  · change ((S s 0x2258ec f m a j c d e).writeReg64 (.gpr 11) (0 ||| (a <<< 0))).advancePC = _
    simp only [mov, put11]
    rfl

theorem L18 : Go orig (S s 0x2258f0 f m a j c d e)
    (S s 0x2258f4 (cmp c (n s)) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
    (by change D.mem 0x2258f0; decide) rfl rfl
    (by change instrAt orig 0x2258f0 = _; decide +kernel) trivial ?_
  · rfl

theorem L19 : Go orig (S s 0x2258f4 f m a j c d e)
    (S s (if ConditionHolds .LS f then 0x2258a8 else 0x2258f8) f m a j c d e) := by
  refine single (.bCond .LS 0xffffffffffffffb4)
    (by change D.mem 0x2258f4; decide) rfl rfl
    (by change instrAt orig 0x2258f4 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .LS f then _ else _) = _
    split
    · change S s (0x2258f4 + 0xffffffffffffffb4) f m a j c d e = _
      rw [show (0x2258f4 + 0xffffffffffffffb4 : W) = 0x2258a8 by decide]
    · rfl

theorem L20 : Go orig (S s 0x2258f8 f m a j c d e)
    (S s 0x225900 f m a j c d e) := by
  refine single (.b 0x8)
    (by change D.mem 0x2258f8; decide) rfl rfl
    (by change instrAt orig 0x2258f8 = _; decide +kernel) trivial ?_
  · rfl

theorem L21 : Go orig (S s 0x2258fc f m a j c d e)
    (S s 0x225900 f m j j c d e) := by
  refine single (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0)
    (by change D.mem 0x2258fc; decide) rfl rfl
    (by change instrAt orig 0x2258fc = _; decide +kernel) trivial ?_
  · change ((S s 0x2258fc f m a j c d e).writeReg64 (.gpr 10) (0 ||| (j <<< 0))).advancePC = _
    simp only [mov, put10]
    rfl

theorem R0 : Go opt (S s 0x2258a8 f m a j c d e)
    (S s 0x2258ac f m (addr s c) j c d e) := by
  refine single (.addSubShift .W64 .ADD (.gpr 10) (.gpr 22) (.gpr 12) .LSL 3)
    (by change D.mem 0x2258a8; decide) rfl rfl
    (by change instrAt opt 0x2258a8 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258a8 f m a j c d e).writeReg64 (.gpr 10) (AddWithCarry64 (base s) (c <<< 3) false).1).advancePC = _
    simp only [plus, put10]
    rfl

theorem R1 (h : m.canRead a 8 = true) (h2 : m.canRead (a+8) 8 = true) : Go opt (S s 0x2258ac f m a j c d e)
    (S s 0x2258b0 f m a j c (m.read64 (a+8)) (m.read64 a)) := by
  refine single (.ldp .W64 false (.gpr 14) (.gpr 13) (.Offset (.gpr 10) 0))
    (by change D.mem 0x2258ac; decide) rfl rfl
    (by change instrAt opt 0x2258ac = _; decide +kernel) (Machine.Perm.top_canRead _ 16) ?_
  · change (if (!(m.canRead (a+0) 8 && m.canRead (a+0+8) 8)) then _ else
      ((((S s 0x2258ac f m a j c d e).writeReg64 (.gpr 14) (m.read64 (a+0))).writeReg64
        (.gpr 13) (m.read64 (a+0+8))).advancePC)) = _
    simp only [show a+0 = a by simp,h,h2,Bool.and_self,Bool.not_true, Bool.false_eq_true, ↓reduceIte,put14,put13]
    rfl

theorem R2 : Go opt (S s 0x2258b0 f m a j c d e)
    (S s 0x2258b4 f m (c+1) j c d e) := by
  refine single (.addSubImm .W64 .ADD (.gpr 10) (.gpr 12) 1 false)
    (by change D.mem 0x2258b0; decide) rfl rfl
    (by change instrAt opt 0x2258b0 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258b0 f m a j c d e).writeReg64 (.gpr 10) (AddWithCarry64 c 1 false).1).advancePC = _
    simp only [plus, put10]
    rfl

theorem R3 : Go opt (S s 0x2258b4 f m a j c d e)
    (S s 0x2258b8 (cmp d e) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0)
    (by change D.mem 0x2258b4; decide) rfl rfl
    (by change instrAt opt 0x2258b4 = _; decide +kernel) trivial ?_
  · rfl

theorem R4 : Go opt (S s 0x2258b8 f m a j c d e)
    (S s 0x2258bc f m (if ConditionHolds .CC f then a else c) j c d e) := by
  refine single (.condSelect .W64 .CSEL (.gpr 10) (.gpr 10) (.gpr 12) .CC)
    (by change D.mem 0x2258b8; decide) rfl rfl
    (by change instrAt opt 0x2258b8 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258b8 f m a j c d e).writeReg64 (.gpr 10) (if ConditionHolds .CC f then a else c)).advancePC = _
    simp only [put10]
    rfl

theorem R5 : Go opt (S s 0x2258bc f m a j c d e)
    (S s 0x2258c0 f m a j c (if ConditionHolds .CC f then d else e) e) := by
  refine single (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC)
    (by change D.mem 0x2258bc; decide) rfl rfl
    (by change instrAt opt 0x2258bc = _; decide +kernel) trivial ?_
  · change ((S s 0x2258bc f m a j c d e).writeReg64 (.gpr 13) (if ConditionHolds .CC f then d else e)).advancePC = _
    simp only [put13]
    rfl

theorem R6 : Go opt (S s 0x2258c0 f m a j c d e)
    (S s 0x2258c4 (cmp (tail s) d) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 13) .LSL 0)
    (by change D.mem 0x2258c0; decide) rfl rfl
    (by change instrAt opt 0x2258c0 = _; decide +kernel) trivial ?_
  · rfl

theorem R7 : Go opt (S s 0x2258c4 f m a j c d e)
    (S s (if ConditionHolds .LS f then 0x2258e0 else 0x2258c8) f m a j c d e) := by
  refine single (.bCond .LS 0x1c)
    (by change D.mem 0x2258c4; decide) rfl rfl
    (by change instrAt opt 0x2258c4 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .LS f then _ else _) = _
    split <;> rfl

theorem R8 (h : m.canWrite (addr s j) 8 = true) : Go opt (S s 0x2258c8 f m a j c d e)
    (S s 0x2258cc f (m.write64 (addr s j) d) a j c d e) := by
  refine single (.str .X64 (.gpr 13) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change D.mem 0x2258c8; decide) rfl rfl
    (by change instrAt opt 0x2258c8 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  · change (if (!m.canWrite (addr s j) 8) then _ else _) = _
    rw [h]; rfl

theorem R9 : Go opt (S s 0x2258cc f m a j c d e)
    (S s 0x2258d0 f m a a c d e) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 10) .LSL 0)
    (by change D.mem 0x2258cc; decide) rfl rfl
    (by change instrAt opt 0x2258cc = _; decide +kernel) trivial ?_
  · change ((S s 0x2258cc f m a j c d e).writeReg64 (.gpr 11) (0 ||| (a <<< 0))).advancePC = _
    simp only [mov, put11]
    rfl

theorem R10 : Go opt (S s 0x2258d0 f m a j c d e)
    (S s 0x2258d4 f m a j (a <<< 1) d e) := by
  refine single (.bitfield .W64 .UBFM (.gpr 12) (.gpr 10) 63 62)
    (by change D.mem 0x2258d0; decide) rfl rfl
    (by change instrAt opt 0x2258d0 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258d0 f m a j c d e).writeReg64 (.gpr 12) (a <<< 1)).advancePC = _
    simp only [put12]
    rfl

theorem R11 : Go opt (S s 0x2258d4 f m a j c d e)
    (S s 0x2258d8 (cmp c (n s)) m a j c d e) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
    (by change D.mem 0x2258d4; decide) rfl rfl
    (by change instrAt opt 0x2258d4 = _; decide +kernel) trivial ?_
  · rfl

theorem R12 : Go opt (S s 0x2258d8 f m a j c d e)
    (S s (if ConditionHolds .LS f then 0x2258a8 else 0x2258dc) f m a j c d e) := by
  refine single (.bCond .LS 0xffffffffffffffd0)
    (by change D.mem 0x2258d8; decide) rfl rfl
    (by change instrAt opt 0x2258d8 = _; decide +kernel) trivial ?_
  · change (if ConditionHolds .LS f then _ else _) = _
    split
    · change S s (0x2258d8 + 0xffffffffffffffd0) f m a j c d e = _
      rw [show (0x2258d8 + 0xffffffffffffffd0 : W) = 0x2258a8 by decide]
    · rfl

theorem R13 : Go opt (S s 0x2258dc f m a j c d e)
    (S s 0x225900 f m a j c d e) := by
  refine single (.b 0x24)
    (by change D.mem 0x2258dc; decide) rfl rfl
    (by change instrAt opt 0x2258dc = _; decide +kernel) trivial ?_
  · rfl

theorem R14 : Go opt (S s 0x2258e0 f m a j c d e)
    (S s 0x2258e4 f m j j c d e) := by
  refine single (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0)
    (by change D.mem 0x2258e0; decide) rfl rfl
    (by change instrAt opt 0x2258e0 = _; decide +kernel) trivial ?_
  · change ((S s 0x2258e0 f m a j c d e).writeReg64 (.gpr 10) (0 ||| (j <<< 0))).advancePC = _
    simp only [mov, put10]
    rfl

theorem R15 : Go opt (S s 0x2258e4 f m a j c d e)
    (S s 0x225900 f m a j c d e) := by
  refine single (.b 0x1c)
    (by change D.mem 0x2258e4; decide) rfl rfl
    (by change instrAt opt 0x2258e4 = _; decide +kernel) trivial ?_
  · rfl


-- The heap is readable through the old tail, writable through the new end.
structure Heap (s : State) (m : Memory) : Prop where
  small : n s < 0x1000000000000000
  capacity : n s + 1 < len s
  rd : ∀ i : W, i ≤ n s + 1 → m.canRead (addr s i) 8 = true
  wr : ∀ i : W, i ≤ n s → m.canWrite (addr s i) 8 = true
  last : key s m (n s+1) = tail s

theorem separate (b i k x y : W) (hi : i < k) (hk : k ≤ 0x1000000000000000)
    (hx : x < 8) (hy : y < 8) : b + (k <<< 3) + x ≠ b + (i <<< 3) + y := by
  bv_omega

theorem nextLt (i k : W) (hi : i ≤ k) (hk : k < 0x1000000000000000) :
    i < k+1 := by bv_omega
theorem nextLe (k : W) (hk : k < 0x1000000000000000) :
    k+1 ≤ 0x1000000000000000 := by bv_omega
theorem inBounds (i k l : W) (hi : i ≤ k) (hk : k < 0x1000000000000000)
    (hl : k+1 < l) : i < l := by bv_omega

theorem Heap.store (h : Heap s m) (hj : j ≤ n s) (v : W) :
    Heap s (m.write64 (addr s j) v) := by
  refine ⟨h.small, h.capacity, fun i hi => canRead_write64 (h.rd i hi),
    fun i hi => canWrite_write64 (h.wr i hi), ?_⟩
  have hn := h.small
  have lt : j < n s + 1 := nextLt j _ hj hn
  have le : n s + 1 ≤ 0x1000000000000000 := nextLe _ hn
  have byte (x : W) (hx : x < 8) :
      (m.write64 (addr s j) v).read8 (addr s (n s+1) + x) =
      m.read8 (addr s (n s+1) + x) := by
    apply Adequacy.read8_writeSized m .X64
    intro y hy
    change y < 8 at hy
    exact separate _ _ _ _ _ lt le hx (by simp [BitVec.lt_def]; omega)
  rw [← h.last]
  unfold key Memory.read64
  simp only [byte 0#64 (by decide), byte 1#64 (by decide), byte 2#64 (by decide), byte 3#64 (by decide),
    byte 4#64 (by decide), byte 5#64 (by decide), byte 6#64 (by decide), byte 7#64 (by decide)]

-- Every run reaches the common continuation. Only NZCV, x13 and x14
-- may differ. The two sides share the entire final Memory object.
def Paired (s u v : State) : Prop :=
  ∃ (m : Memory) (i c d e d' e' : W) (f g : PState),
    Exec orig NoCompiler.Perm.top D (· = S s 0x225900 f m i i c d e) u ∧
    Exec opt NoCompiler.Perm.top D (· = S s 0x225900 g m i i c d' e') v

theorem back {u v u' v' : State} (l : Go orig u u') (r : Go opt v v')
    (h : Paired s u' v') : Paired s u v := by
  obtain ⟨m,i,c,d,e,d',e',f,g,hl,hr⟩ := h
  exact ⟨m,i,c,d,e,d',e',f,g,l _ hl,r _ hr⟩

variable {g : PState} {a' d' e' i : W}

theorem finish : Paired s (S s 0x225900 f m i i c d e) (S s 0x225900 g m i i c d' e') := by
  have out : ¬ D.mem 0x225900 := by decide
  exact ⟨m,i,c,d,e,d',e',f,g, .done ⟨fun h => out h.1,rfl⟩, .done ⟨fun h => out h.1,rfl⟩⟩

theorem stop (hl : tail s ≤ d) (hr : tail s ≤ d') :
    Paired s (S s 0x2258d4 f m a j c d e) (S s 0x2258c0 g m a' j c d' e') := by
  apply back (L11.trans L12) (R6.trans R7)
  simp only [ls,hl,hr,decide_true,↓reduceIte]
  exact back L21 (R14.trans R15) finish

-- Discharge the old bounds check and reload the selected key.
theorem reload (h : Heap s m) (hi : i ≤ n s) :
    Go orig (S s 0x2258c8 f m i j c d e)
      (S s 0x2258d4 (cmp i (len s)) m i j c (key s m i) e) := by
  have hn := h.small
  have cap := h.capacity
  have ok : i < len s := inBounds i _ _ hi hn cap
  apply Go.trans (L8.trans L9)
  simp only [cs,ok,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact L10 (h.rd i (BitVec.le_of_lt (nextLt i _ hi hn)))

abbrev EntryPair (s : State) (m : Memory) (j : W) :=
  ∀ (f g : PState) (a d e a' d' e' : W),
    Paired s (S s 0x2258a8 f m a j (j <<< 1) d e)
             (S s 0x2258a8 g m a' j (j <<< 1) d' e')

-- After selection both machines agree on the child and its key.
theorem descend (h : Heap s m) (hj : j ≤ n s)
    (again : (i <<< 1) ≤ n s → EntryPair s (m.write64 (addr s j) d) i) :
    Paired s (S s 0x2258d4 f m i j c d e) (S s 0x2258c0 g m i j c d e') := by
  by_cases halt : tail s ≤ d
  · exact stop halt halt
  apply back (L11.trans L12) (R6.trans R7)
  simp only [ls,halt,decide_false,Bool.false_eq_true,↓reduceIte]
  apply back (L13.trans L14) (R8 (h.wr j hj))
  have safe := inBounds _ _ _ hj h.small h.capacity
  simp only [cs,safe,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  apply back (L15.trans (L16 (h.wr j hj))) (R9.trans R10)
  apply back (L17.trans (L18.trans L19)) (R11.trans R12)
  by_cases more : (i <<< 1) ≤ n s
  · simp only [ls,more,decide_true,↓reduceIte]
    exact again more _ _ _ _ _ _ _ _
  · simp only [ls,more,decide_false,Bool.false_eq_true,↓reduceIte]
    exact back L20 R13 finish

theorem nextAddr (s : State) (i : W) : addr s i + 8 = addr s (i+1) := by
  unfold addr
  generalize base s = b
  bv_omega

theorem childFacts (p k : W) (hp : 0 < p) (hj : p ≤ k)
    (hk : k < 0x1000000000000000) (hc : (p <<< 1) ≤ k) :
    p < (p <<< 1) ∧ p < (p <<< 1)+1 ∧
    ((p <<< 1) ||| (1 : W)) = (p <<< 1)+1 ∧ (p <<< 1)+1 ≤ k+1 ∧
    ((p <<< 1) < k → (p <<< 1)+1 ≤ k) ∧
    (¬ (p <<< 1) < k → (p <<< 1) = k) := by
  have eq : ((p <<< 1) ||| (1 : W)) = (p <<< 1)+1 := by
    symm
    apply BitVec.add_eq_or_of_and_eq_zero
    ext i hi
    by_cases h : i = 0
    · subst i; simp
    · simp [BitVec.getElem_one, h]
  rw [eq]
  simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (0 : W).toNat = 0 by rfl, show (1 : W).toNat = 1 by rfl,
    show (0x1000000000000000 : W).toNat = 0x1000000000000000 by rfl] at *
  have small : p.toNat * 2 ^ 1 < 2 ^ 64 := by omega
  simp only [Nat.mod_eq_of_lt small] at *
  refine ⟨?_, ?_, trivial, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro last
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt small]
    omega

theorem iteration (h : Heap s m) (hp : 0 < j) (hj : j ≤ n s)
    (hc : (j <<< 1) ≤ n s)
    (ih : ∀ (i v : W), j < i → i ≤ n s → (i <<< 1) ≤ n s →
        EntryPair s (m.write64 (addr s j) v) i) :
    EntryPair s m j := by
  intro f g a d e a' d' e'
  obtain ⟨jl,jr,even,within,rightOK,onlyLeft⟩ := childFacts j _ hp hj h.small hc
  have rd := h.rd _ (BitVec.le_of_lt (nextLt _ _ hc h.small))
  have rd' := h.rd _ within
  have pair := rd'
  rw [← nextAddr] at pair
  apply back (L0.trans L1) (R0.trans (R1 rd pair))
  rw [nextAddr]
  apply back (fun _ x => x)
    (R2.trans (R3.trans (R4.trans R5)))
  let l := key s m (j <<< 1)
  let r := key s m ((j <<< 1)+1)
  change Paired s _ (S s 0x2258c0 (cmp r l) m
    (if ConditionHolds .CC (cmp r l) then (j <<< 1)+1 else (j <<< 1)) j (j <<< 1)
    (if ConditionHolds .CC (cmp r l) then r else l) l)
  by_cases both : (j <<< 1) < n s
  · simp only [cs,both,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    apply back L2 (fun _ x => x)
    rw [even]
    apply back ((L3 rd).trans ((L4 rd').trans (L5.trans L6))) (fun _ x => x)
    by_cases pick : r < l
    · simp only [cc, l, r, show key s m ((j <<< 1)+1) < key s m (j <<< 1) from pick,
        decide_true,↓reduceIte]
      apply back (reload h (rightOK both)) (fun _ x => x)
      exact descend h hj (ih _ _ jr (rightOK both))
    · simp only [cc, l, r, show ¬ key s m ((j <<< 1)+1) < key s m (j <<< 1) from pick,
        decide_false,Bool.false_eq_true,↓reduceIte]
      apply back (L7.trans (reload h hc)) (fun _ x => x)
      exact descend h hj (ih _ _ jl hc)
  · simp only [cs,both,decide_false,Bool.not_false,↓reduceIte]
    apply back (L7.trans (reload h hc)) (fun _ x => x)
    have sent : r = tail s := by unfold r; rw [onlyLeft both,h.last]
    by_cases pick : r < l
    · simp only [cc,pick,decide_true,↓reduceIte]
      rw [sent] at pick
      exact stop (BitVec.le_of_lt pick) (by rw [sent]; exact BitVec.le_refl _)
    · simp only [cc,pick,decide_false,Bool.false_eq_true,↓reduceIte]
      exact descend h hj (ih _ _ jl hc)

-- Each continued iteration strictly decreases n-j, in natural numbers.
theorem loop {m : Memory} {j : W} (h : Heap s m) (hp : 0 < j) (hj : j ≤ n s)
    (hc : (j <<< 1) ≤ n s) : EntryPair s m j := by
  apply iteration h hp hj hc
  intro i v hi hin hi2
  exact loop (h.store hj v) (BitVec.lt_trans hp hi) hin hi2
termination_by (n s).toNat - j.toNat
decreasing_by
  have he := BitVec.lt_def.mp hi
  have he' := BitVec.le_def.mp hin
  omega

def Entry (s : State) : Prop :=
  s.pc = 0x2258a8 ∧ s.status = .Running ∧ Heap s s.mem ∧
  0 < s.regs.read 11 ∧ s.regs.read 11 ≤ n s ∧
  s.regs.read 12 = s.regs.read 11 <<< 1 ∧ s.regs.read 12 ≤ n s

theorem region_total (h : Entry s) : Paired s s s := by
  obtain ⟨pc0,live,heap,pos,bound,twice,child⟩ := h
  rw [twice] at child
  have eq : S s 0x2258a8 s.pstate s.mem (s.regs.read 10) (s.regs.read 11)
      (s.regs.read 11 <<< 1) (s.regs.read 13) (s.regs.read 14) = s := by
    rw [← twice, ← pc0]
    simp only [S, ← live]
    have rf : (fun r : BitVec 5 => if r = 10 then s.regs.read 10 else
        if r = 11 then s.regs.read 11 else if r = 12 then s.regs.read 12 else
        if r = 13 then s.regs.read 13 else if r = 14 then s.regs.read 14 else
        s.regs.read r) = s.regs.regs := by
      funext r
      repeat' first | split | subst r | rfl
    rw [rf]
  have done := loop heap pos bound child s.pstate s.pstate
    (s.regs.read 10) (s.regs.read 13) (s.regs.read 14)
    (s.regs.read 10) (s.regs.read 13) (s.regs.read 14)
  rw [eq] at done
  exact done

def Agree (l r : State) : Prop :=
  l.pc = 0x225900 ∧ r.pc = 0x225900 ∧ l.status = .Running ∧ r.status = .Running ∧
  l.mem = r.mem ∧ l.sp = r.sp ∧ l.vregs = r.vregs ∧
  ∀ x : BitVec 5, x ≠ 13 → x ≠ 14 → l.regs.read x = r.regs.read x

theorem region_equiv {l r : State} (h : Entry s)
    (hl : Rel.Run orig D s l) (hr : Rel.Run opt D s r) : Agree l r := by
  obtain ⟨m,i,c,d,e,d',e',f,g,left,right⟩ := region_total h
  have el := Core.Exec.run_all (fun _ _ _ _ st => st) left l hl
  have er := Core.Exec.run_all (fun _ _ _ _ st => st) right r hr
  subst l r
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro x hx hy
  simp only [S,RegFile.read,hx,hy,↓reduceIte]

#print axioms region_total
#print axioms region_equiv
end London
