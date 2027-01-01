import PopEquiv
namespace London.Push
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def DB : Dom := [(0x225a30,80)]
def DQ : Dom := [(0x225a1c,60)]
def left : Code := ⟨0x225a30, #[
  0xaa1503eb#32, 0x54000203#32, 0xaa1503ec#32, 0xd341fd8b#32,
  0xeb1a017f#32, 0x54002022#32, 0xf86b7acd#32, 0xeb0a01bf#32,
  0x54000109#32, 0xeb1a019f#32, 0x54002022#32, 0xf1000d9f#32,
  0xf82c7acd#32, 0xaa0b03ec#32, 0x54fffea8#32, 0x14000002#32,
  0xaa0c03eb#32, 0xeb1a017f#32, 0x540023c2#32, 0xf82b7aca#32]⟩
def right : Code := ⟨0x225a1c, #[
  0xaa1503eb#32, 0xeb1a017f#32, 0x54002662#32, 0xf100057f#32,
  0x54000149#32, 0x9100096c#32, 0xd342fd8c#32, 0xf86c7ace#32,
  0xeb0a01df#32, 0x540000a9#32, 0xf82b7ace#32, 0xaa0c03eb#32,
  0xf100057f#32, 0x54ffff08#32, 0xf82b7aca#32]⟩
def Steps (D : Dom) (code : Code) (u v : State) : Prop :=
  ∀ Q, Exec code NoCompiler.Perm.top D Q v → Exec code NoCompiler.Perm.top D Q u

theorem Steps.trans {D : Dom} {code : Code} {u v w : State} (h : Steps D code u v) (k : Steps D code v w) :
    Steps D code u w := fun Q hq => h Q (k Q hq)

theorem single {D : Dom} {code : Code} {u v : State} (i : Instr)
    (hd : D.mem u.pc) (hu : u.status = .Running) (hv : v.status = .Running)
    (hi : instrAt code u.pc = some i) (hok : InstrOk NoCompiler.Perm.top i u)
    (he : exec i u = v) : Steps D code u v := by
  subst v
  intro Q h
  refine Core.Reach.step ⟨hd,hu⟩ ⟨_, Step.exec hu hi hok hv⟩ ?_
  intro t ht
  rw [(Step.upstream hi hok ht).1]
  exact h

variable {s : State} {pc a j c d e z p q r t u v : W} {m : Memory} {f : PState}

theorem B30 : Steps DB left (S s 0x225a30 f m a j c d e z p q r t u)
    (S s 0x225a34 f m a (n s) c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 21) .LSL 0)
    (by change DB.mem 0x225a30; decide) rfl rfl
    (by change instrAt left 0x225a30 = _; decide +kernel) trivial ?_
  change ((S s 0x225a30 f m a j c d e z p q r t u).writeReg64 (.gpr 11) (0 ||| ((n s) <<< 0))).advancePC = _
  simp only [mov, put11]
  rfl

theorem B34 : Steps DB left (S s 0x225a34 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CC f then 0x225a74 else 0x225a38) f m a j c d e z p q r t u) := by
  refine single (.bCond .CC 0x40)
    (by change DB.mem 0x225a34; decide) rfl rfl
    (by change instrAt left 0x225a34 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CC f then _ else _) = _
  split <;> rfl

theorem B38 : Steps DB left (S s 0x225a38 f m a j c d e z p q r t u)
    (S s 0x225a3c f m a j (n s) d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 12) .xzr (.gpr 21) .LSL 0)
    (by change DB.mem 0x225a38; decide) rfl rfl
    (by change instrAt left 0x225a38 = _; decide +kernel) trivial ?_
  change ((S s 0x225a38 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (0 ||| ((n s) <<< 0))).advancePC = _
  simp only [mov, put12]
  rfl

theorem B3c : Steps DB left (S s 0x225a3c f m a j c d e z p q r t u)
    (S s 0x225a40 f m a (c >>> 1) c d e z p q r t u) := by
  refine single (.bitfield .W64 .UBFM (.gpr 11) (.gpr 12) 1 63)
    (by change DB.mem 0x225a3c; decide) rfl rfl
    (by change instrAt left 0x225a3c = _; decide +kernel) trivial ?_
  change ((S s 0x225a3c f m a j c d e z p q r t u).writeReg64 (.gpr 11) (c >>> 1)).advancePC = _
  simp only [put11]
  rfl

theorem B40 : Steps DB left (S s 0x225a40 f m a j c d e z p q r t u)
    (S s 0x225a44 (cmp j (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0)
    (by change DB.mem 0x225a40; decide) rfl rfl
    (by change instrAt left 0x225a40 = _; decide +kernel) trivial ?_
  rfl

theorem B44 : Steps DB left (S s 0x225a44 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225e48 else 0x225a48) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x404)
    (by change DB.mem 0x225a44; decide) rfl rfl
    (by change instrAt left 0x225a44 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem B48 (h : m.canRead (addr s j) 8 = true) : Steps DB left (S s 0x225a48 f m a j c d e z p q r t u)
    (S s 0x225a4c f m a j c (key s m j) e z p q r t u) := by
  refine single (.ldr .W64 .X64 false (.gpr 13) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change DB.mem 0x225a48; decide) rfl rfl
    (by change instrAt left 0x225a48 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (addr s j) 8) then _ else ((S s 0x225a48 f m a j c d e z p q r t u).writeReg64 (.gpr 13) (key s m j)).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
  rfl

theorem B4c : Steps DB left (S s 0x225a4c f m a j c d e z p q r t u)
    (S s 0x225a50 (cmp d a) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 10) .LSL 0)
    (by change DB.mem 0x225a4c; decide) rfl rfl
    (by change instrAt left 0x225a4c = _; decide +kernel) trivial ?_
  rfl

theorem B50 : Steps DB left (S s 0x225a50 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .LS f then 0x225a70 else 0x225a54) f m a j c d e z p q r t u) := by
  refine single (.bCond .LS 0x20)
    (by change DB.mem 0x225a50; decide) rfl rfl
    (by change instrAt left 0x225a50 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .LS f then _ else _) = _
  split <;> rfl

theorem B54 : Steps DB left (S s 0x225a54 f m a j c d e z p q r t u)
    (S s 0x225a58 (cmp c (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 26) .LSL 0)
    (by change DB.mem 0x225a54; decide) rfl rfl
    (by change instrAt left 0x225a54 = _; decide +kernel) trivial ?_
  rfl

theorem B58 : Steps DB left (S s 0x225a58 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225e5c else 0x225a5c) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x404)
    (by change DB.mem 0x225a58; decide) rfl rfl
    (by change instrAt left 0x225a58 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem B5c : Steps DB left (S s 0x225a5c f m a j c d e z p q r t u)
    (S s 0x225a60 (cmp c 3) m a j c d e z p q r t u) := by
  refine single (.addSubImm .W64 .SUBS .xzr (.gpr 12) 3 false)
    (by change DB.mem 0x225a5c; decide) rfl rfl
    (by change instrAt left 0x225a5c = _; decide +kernel) trivial ?_
  rfl

theorem B60 (h : m.canWrite (addr s c) 8 = true) : Steps DB left (S s 0x225a60 f m a j c d e z p q r t u)
    (S s 0x225a64 f (m.write64 (addr s c) d) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 13) (.RegOffset (.gpr 22) (.gpr 12) .UXTX 3))
    (by change DB.mem 0x225a60; decide) rfl rfl
    (by change instrAt left 0x225a60 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s c) 8) then _ else _) = _
  rw [h]; rfl

theorem B64 : Steps DB left (S s 0x225a64 f m a j c d e z p q r t u)
    (S s 0x225a68 f m a j j d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 12) .xzr (.gpr 11) .LSL 0)
    (by change DB.mem 0x225a64; decide) rfl rfl
    (by change instrAt left 0x225a64 = _; decide +kernel) trivial ?_
  change ((S s 0x225a64 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (0 ||| (j <<< 0))).advancePC = _
  simp only [mov, put12]
  rfl

theorem B68 : Steps DB left (S s 0x225a68 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .HI f then 0x225a3c else 0x225a6c) f m a j c d e z p q r t u) := by
  refine single (.bCond .HI 0xffffffffffffffd4)
    (by change DB.mem 0x225a68; decide) rfl rfl
    (by change instrAt left 0x225a68 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split
  · change S s (0x225a68 + 0xffffffffffffffd4) f m a j c d e z p q r t u = _
    rw [show (0x225a68 + 0xffffffffffffffd4 : W) = 0x225a3c by decide]
  · rfl

theorem B6c : Steps DB left (S s 0x225a6c f m a j c d e z p q r t u)
    (S s 0x225a74 f m a j c d e z p q r t u) := by
  refine single (.b 8)
    (by change DB.mem 0x225a6c; decide) rfl rfl
    (by change instrAt left 0x225a6c = _; decide +kernel) trivial ?_
  rfl

theorem B70 : Steps DB left (S s 0x225a70 f m a j c d e z p q r t u)
    (S s 0x225a74 f m a c c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 12) .LSL 0)
    (by change DB.mem 0x225a70; decide) rfl rfl
    (by change instrAt left 0x225a70 = _; decide +kernel) trivial ?_
  change ((S s 0x225a70 f m a j c d e z p q r t u).writeReg64 (.gpr 11) (0 ||| (c <<< 0))).advancePC = _
  simp only [mov, put11]
  rfl

theorem B74 : Steps DB left (S s 0x225a74 f m a j c d e z p q r t u)
    (S s 0x225a78 (cmp j (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0)
    (by change DB.mem 0x225a74; decide) rfl rfl
    (by change instrAt left 0x225a74 = _; decide +kernel) trivial ?_
  rfl

theorem B78 : Steps DB left (S s 0x225a78 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225ef0 else 0x225a7c) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x478)
    (by change DB.mem 0x225a78; decide) rfl rfl
    (by change instrAt left 0x225a78 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem B7c (h : m.canWrite (addr s j) 8 = true) : Steps DB left (S s 0x225a7c f m a j c d e z p q r t u)
    (S s 0x225a80 f (m.write64 (addr s j) a) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 10) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change DB.mem 0x225a7c; decide) rfl rfl
    (by change instrAt left 0x225a7c = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s j) 8) then _ else _) = _
  rw [h]; rfl

theorem Q1c : Steps DQ right (S s 0x225a1c f m a j c d e z p q r t u)
    (S s 0x225a20 f m a (n s) c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 21) .LSL 0)
    (by change DQ.mem 0x225a1c; decide) rfl rfl
    (by change instrAt right 0x225a1c = _; decide +kernel) trivial ?_
  change ((S s 0x225a1c f m a j c d e z p q r t u).writeReg64 (.gpr 11) (0 ||| ((n s) <<< 0))).advancePC = _
  simp only [mov, put11]
  rfl

theorem Q20 : Steps DQ right (S s 0x225a20 f m a j c d e z p q r t u)
    (S s 0x225a24 (cmp j (len s)) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0)
    (by change DQ.mem 0x225a20; decide) rfl rfl
    (by change instrAt right 0x225a20 = _; decide +kernel) trivial ?_
  rfl

theorem Q24 : Steps DQ right (S s 0x225a24 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x225ef0 else 0x225a28) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 0x4cc)
    (by change DQ.mem 0x225a24; decide) rfl rfl
    (by change instrAt right 0x225a24 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem Q28 : Steps DQ right (S s 0x225a28 f m a j c d e z p q r t u)
    (S s 0x225a2c (cmp j 1) m a j c d e z p q r t u) := by
  refine single (.addSubImm .W64 .SUBS .xzr (.gpr 11) 1 false)
    (by change DQ.mem 0x225a28; decide) rfl rfl
    (by change instrAt right 0x225a28 = _; decide +kernel) trivial ?_
  rfl

theorem Q2c : Steps DQ right (S s 0x225a2c f m a j c d e z p q r t u)
    (S s (if ConditionHolds .LS f then 0x225a54 else 0x225a30) f m a j c d e z p q r t u) := by
  refine single (.bCond .LS 0x28)
    (by change DQ.mem 0x225a2c; decide) rfl rfl
    (by change instrAt right 0x225a2c = _; decide +kernel) trivial ?_
  change (if ConditionHolds .LS f then _ else _) = _
  split <;> rfl

theorem Q30 : Steps DQ right (S s 0x225a30 f m a j c d e z p q r t u)
    (S s 0x225a34 f m a j (j + 2) d e z p q r t u) := by
  refine single (.addSubImm .W64 .ADD (.gpr 12) (.gpr 11) 2 false)
    (by change DQ.mem 0x225a30; decide) rfl rfl
    (by change instrAt right 0x225a30 = _; decide +kernel) trivial ?_
  change ((S s 0x225a30 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (AddWithCarry64 j 2 false).1).advancePC = _
  simp only [plus, put12]
  rfl

theorem Q34 : Steps DQ right (S s 0x225a34 f m a j c d e z p q r t u)
    (S s 0x225a38 f m a j (c >>> 2) d e z p q r t u) := by
  refine single (.bitfield .W64 .UBFM (.gpr 12) (.gpr 12) 2 63)
    (by change DQ.mem 0x225a34; decide) rfl rfl
    (by change instrAt right 0x225a34 = _; decide +kernel) trivial ?_
  change ((S s 0x225a34 f m a j c d e z p q r t u).writeReg64 (.gpr 12) (c >>> 2)).advancePC = _
  simp only [put12]
  rfl

theorem Q38 (h : m.canRead (addr s c) 8 = true) : Steps DQ right (S s 0x225a38 f m a j c d e z p q r t u)
    (S s 0x225a3c f m a j c d (key s m c) z p q r t u) := by
  refine single (.ldr .W64 .X64 false (.gpr 14) (.RegOffset (.gpr 22) (.gpr 12) .UXTX 3))
    (by change DQ.mem 0x225a38; decide) rfl rfl
    (by change instrAt right 0x225a38 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (addr s c) 8) then _ else ((S s 0x225a38 f m a j c d e z p q r t u).writeReg64 (.gpr 14) (key s m c)).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put14]
  rfl

theorem Q3c : Steps DQ right (S s 0x225a3c f m a j c d e z p q r t u)
    (S s 0x225a40 (cmp e a) m a j c d e z p q r t u) := by
  refine single (.addSubShift .W64 .SUBS .xzr (.gpr 14) (.gpr 10) .LSL 0)
    (by change DQ.mem 0x225a3c; decide) rfl rfl
    (by change instrAt right 0x225a3c = _; decide +kernel) trivial ?_
  rfl

theorem Q40 : Steps DQ right (S s 0x225a40 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .LS f then 0x225a54 else 0x225a44) f m a j c d e z p q r t u) := by
  refine single (.bCond .LS 0x14)
    (by change DQ.mem 0x225a40; decide) rfl rfl
    (by change instrAt right 0x225a40 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .LS f then _ else _) = _
  split <;> rfl

theorem Q44 (h : m.canWrite (addr s j) 8 = true) : Steps DQ right (S s 0x225a44 f m a j c d e z p q r t u)
    (S s 0x225a48 f (m.write64 (addr s j) e) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 14) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change DQ.mem 0x225a44; decide) rfl rfl
    (by change instrAt right 0x225a44 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s j) 8) then _ else _) = _
  rw [h]; rfl

theorem Q48 : Steps DQ right (S s 0x225a48 f m a j c d e z p q r t u)
    (S s 0x225a4c f m a c c d e z p q r t u) := by
  refine single (.logicalShift .W64 .ORR (.gpr 11) .xzr (.gpr 12) .LSL 0)
    (by change DQ.mem 0x225a48; decide) rfl rfl
    (by change instrAt right 0x225a48 = _; decide +kernel) trivial ?_
  change ((S s 0x225a48 f m a j c d e z p q r t u).writeReg64 (.gpr 11) (0 ||| (c <<< 0))).advancePC = _
  simp only [mov, put11]
  rfl

theorem Q4c : Steps DQ right (S s 0x225a4c f m a j c d e z p q r t u)
    (S s 0x225a50 (cmp j 1) m a j c d e z p q r t u) := by
  refine single (.addSubImm .W64 .SUBS .xzr (.gpr 11) 1 false)
    (by change DQ.mem 0x225a4c; decide) rfl rfl
    (by change instrAt right 0x225a4c = _; decide +kernel) trivial ?_
  rfl

theorem Q50 : Steps DQ right (S s 0x225a50 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .HI f then 0x225a30 else 0x225a54) f m a j c d e z p q r t u) := by
  refine single (.bCond .HI 0xffffffffffffffe0)
    (by change DQ.mem 0x225a50; decide) rfl rfl
    (by change instrAt right 0x225a50 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split
  · change S s (0x225a50 + 0xffffffffffffffe0) f m a j c d e z p q r t u = _
    rw [show (0x225a50 + 0xffffffffffffffe0 : W) = 0x225a30 by decide]
  · rfl

theorem Q54 (h : m.canWrite (addr s j) 8 = true) : Steps DQ right (S s 0x225a54 f m a j c d e z p q r t u)
    (S s 0x225a58 f (m.write64 (addr s j) a) a j c d e z p q r t u) := by
  refine single (.str .X64 (.gpr 10) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 3))
    (by change DQ.mem 0x225a54; decide) rfl rfl
    (by change instrAt right 0x225a54 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (addr s j) 8) then _ else _) = _
  rw [h]; rfl

end London.Push
