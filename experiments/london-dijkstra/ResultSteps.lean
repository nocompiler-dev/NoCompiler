import ResultBase
namespace London.Query.Output
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {P : Plan} {s l r u v : State}

def Guard (P : Plan) (s : State) (pc : W) (l r : State) : Prop :=
  match pc.toNat with
  | 0x225a84 => CSR.Disjoint P.work s (get l 29 + 18446744073709551504) ∧
      (l.mem.canRead (get l 29 + 18446744073709551504) 8) = true ∧
      (r.mem.canRead (get r 29 + 18446744073709551504) 8) = true
  | 0x225a8c => ConditionHolds .CS l.pstate = false
  | 0x225a90 => CSR.Disjoint P.work s (get l 29 + 18446744073709551520) ∧
      (l.mem.canRead (get l 29 + 18446744073709551520) 8) = true ∧
      (r.mem.canRead (get r 29 + 18446744073709551520) 8) = true
  | 0x225a9c => (l.mem.canRead (get l 1 + 0) 8) = true ∧
      (∃ k, (P.layout s).live k ∧ (get l 1 + 0) = (P.layout s).distance k ∧ (get r 1 + 0) = (P.layout s).packed k) ∧
      (r.mem.canRead (get r 1 + 0) 4) = true
  | 0x225aa4 => ConditionHolds .EQ l.pstate = false
  | 0x225ab0 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 96) ∧
      CSR.Disjoint P.work s ((l.sp + 96) + 8) ∧
      (l.mem.canRead (l.sp + 96) 8 && l.mem.canRead ((l.sp + 96) + 8) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 96) 8 && r.mem.canRead ((r.sp + 96) + 8) 8) = true
  | 0x225ab8 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 96) ∧
      CSR.Disjoint P.work s ((l.sp + 96) + 8) ∧
      (l.mem.canRead (l.sp + 96) 8 && l.mem.canRead ((l.sp + 96) + 8) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 96) 8 && r.mem.canRead ((r.sp + 96) + 8) 8) = true
  | 0x225ac4 => ConditionHolds .CS l.pstate = false
  | 0x225ac8 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 80) ∧
      (l.mem.canRead (l.sp + 80) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 80) 8) = true
  | 0x225adc => Away (P.layout s) (get l 10) ∧
      CSR.PublicWord s P.io (get l 10) ∧
      (l.mem.canWrite (get l 10) 8) = true ∧
      (r.mem.canWrite (get r 10) 8) = true
  | 0x225ae0 => ConditionHolds .CS l.pstate = false
  | 0x225ae4 => (l.mem.canRead (get l 29 + 18446744073709551512) 8) = true
  | 0x225ae8 => (l.mem.canRead (get l 12 + (get l 23 <<< 3)) 8) = true ∧
      (∃ k, (P.layout s).live k ∧ (get l 12 + (get l 23 <<< 3)) = (P.layout s).parent k ∧ get r 12 = (P.layout s).packed k ∧ l.mem.read64 ((P.layout s).distance k) ≠ 0xffffffff) ∧
      (r.mem.canRead (get r 12 + 4) 4) = true
  | 0x225afc => ConditionHolds .NE l.pstate = true
  | 0x225b00 => False
  | 0x225b04 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 96) ∧
      (l.mem.canRead (l.sp + 96) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 96) 8) = true
  | 0x225b10 => ConditionHolds .CS l.pstate = false
  | 0x225b14 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 80) ∧
      (l.mem.canRead (l.sp + 80) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 80) 8) = true
  | 0x225b18 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 64) ∧
      (l.mem.canRead (l.sp + 64) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 64) 8) = true
  | 0x225b1c => Away (P.layout s) (get l 8 + (get l 23 <<< 3)) ∧
      CSR.PublicWord s P.io (get l 8 + (get l 23 <<< 3)) ∧
      (l.mem.canWrite (get l 8 + (get l 23 <<< 3)) 8) = true ∧
      (r.mem.canWrite (get r 8 + (get r 23 <<< 3)) 8) = true
  | 0x225b20 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 128) ∧
      (l.mem.canRead (l.sp + 128) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 128) 8) = true
  | 0x225b2c => ConditionHolds .EQ l.pstate = false
  | 0x225b30 => l.spAligned = true ∧
      CSR.Disjoint P.work s (l.sp + 72) ∧
      (l.mem.canRead (l.sp + 72) 8) = true ∧
      r.spAligned = true ∧
      (r.mem.canRead (r.sp + 72) 8) = true
  | 0x225b34 => (l.mem.canRead (get l 1 + 0) 8) = true ∧
      (∃ k, (P.layout s).live k ∧ (get l 1 + 0) = (P.layout s).distance k ∧ (get r 1 + 0) = (P.layout s).packed k) ∧
      (r.mem.canRead (get r 1 + 0) 4) = true
  | 0x225b40 => Away (P.layout s) (get l 19 + 0) ∧
      CSR.PublicWord s P.io (get l 19 + 0) ∧
      Away (P.layout s) ((get l 19 + 0) + 8) ∧
      CSR.PublicWord s P.io ((get l 19 + 0) + 8) ∧
      (l.mem.canWrite (get l 19 + 0) 8 && l.mem.canWrite ((get l 19 + 0) + 8) 8) = true ∧
      (r.mem.canWrite (get r 19 + 0) 8 && r.mem.canWrite ((get r 19 + 0) + 8) 8) = true
  | 0x225b44 => Away (P.layout s) (get l 19 + 16) ∧
      CSR.PublicWord s P.io (get l 19 + 16) ∧
      (l.mem.canWrite (get l 19 + 16) 8) = true ∧
      (r.mem.canWrite (get r 19 + 16) 8) = true
  | _ => True

theorem stepa84 (h : Sync P s 0x225a84 l r) (g : Guard P s 0x225a84 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show CSR.Disjoint P.work s (get l 29 + 18446744073709551504) ∧ (l.mem.canRead (get l 29 + 18446744073709551504) 8) = true ∧ (r.mem.canRead (get r 29 + 18446744073709551504) 8) = true from g) with ⟨pub0,okl,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 28) (.UnscaledOffset (.gpr 29) 18446744073709551504))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!(l.mem.canRead (get l 29 + 18446744073709551504) 8)) then _ else advance (write l 28 (l.mem.read64 (get l 29 + 18446744073709551504))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 28) (.UnscaledOffset (.gpr 29) 18446744073709551504))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!(r.mem.canRead (get r 29 + 18446744073709551504) 8)) then _ else advance (write r 28 (r.mem.read64 (get r 29 + 18446744073709551504))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225a88, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 28 (l.mem.read64 (get l 29 + 18446744073709551504)) (r.mem.read64 (get r 29 + 18446744073709551504)) (by rw [← h.regs 29 (by decide)]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225a88 = true) f).elim)⟩

theorem stepa88 (h : Sync P s 0x225a88 l r) (_g : Guard P s 0x225a88 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 27) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 23) (get l 27))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 27) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 23) (get r 27))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225a8c, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 23 (by decide), h.regs 27 (by decide)]))⟩

theorem stepa8c (h : Sync P s 0x225a8c l r) (g : Guard P s 0x225a8c l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .CS l.pstate = false from g) with exitOk
  have el := decode (inst := (.bCond .CS 1588)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .CS l.pstate then advance l (l.pc + 1588) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .CS 1588)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .CS r.pstate then advance r (r.pc + 1588) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [el,er]
  exact ⟨0x225a90, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225a90 = true) f).elim)⟩

theorem stepa90 (h : Sync P s 0x225a90 l r) (g : Guard P s 0x225a90 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show CSR.Disjoint P.work s (get l 29 + 18446744073709551520) ∧ (l.mem.canRead (get l 29 + 18446744073709551520) 8) = true ∧ (r.mem.canRead (get r 29 + 18446744073709551520) 8) = true from g) with ⟨pub0,okl,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 21) (.UnscaledOffset (.gpr 29) 18446744073709551520))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!(l.mem.canRead (get l 29 + 18446744073709551520) 8)) then _ else advance (write l 21 (l.mem.read64 (get l 29 + 18446744073709551520))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 21) (.UnscaledOffset (.gpr 29) 18446744073709551520))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!(r.mem.canRead (get r 29 + 18446744073709551520) 8)) then _ else advance (write r 21 (r.mem.read64 (get r 29 + 18446744073709551520))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225a94, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 21 (l.mem.read64 (get l 29 + 18446744073709551520)) (r.mem.read64 (get r 29 + 18446744073709551520)) (by rw [← h.regs 29 (by decide)]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225a94 = true) f).elim)⟩

theorem stepa94 (h : Sync P s 0x225a94 l r) (_g : Guard P s 0x225a94 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.moveWide .W32 .MOVN (.gpr 9) 0 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 9 (Pop.w32 (~~~((0#16).zeroExtend 64 <<< 0)))) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.moveWide .W32 .MOVN (.gpr 9) 0 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 9 (Pop.w32 (~~~((0#16).zeroExtend 64 <<< 0)))) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225a98, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 9 (Pop.w32 (~~~((0#16).zeroExtend 64 <<< 0))) (Pop.w32 (~~~((0#16).zeroExtend 64 <<< 0))) rfl (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225a98 = true) f).elim)⟩

theorem stepa98 (h : Sync P s 0x225a98 l r) (_g : Guard P s 0x225a98 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .ADD (.gpr 1) (.gpr 21) (.gpr 23) .LSL 3)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 1 ((AddWithCarry64 (get l 21) (get l 23 <<< 3) false).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .ADD (.gpr 1) (.gpr 21) (.gpr 23) .LSL 3)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 1 ((AddWithCarry64 (get r 21) (get r 23 <<< 3) false).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225a9c, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 1 ((AddWithCarry64 (get l 21) (get l 23 <<< 3) false).1) ((AddWithCarry64 (get r 21) (get r 23 <<< 3) false).1) (by rw [h.regs 21 (by decide), h.regs 23 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225a9c = true) f).elim)⟩

theorem stepa9c (h : Sync P s 0x225a9c l r) (g : Guard P s 0x225a9c l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show (l.mem.canRead (get l 1 + 0) 8) = true ∧ (∃ k, (P.layout s).live k ∧ (get l 1 + 0) = (P.layout s).distance k ∧ (get r 1 + 0) = (P.layout s).packed k) ∧ (r.mem.canRead (get r 1 + 0) 4) = true from g) with ⟨okl,layout,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 1) 0))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!(l.mem.canRead (get l 1 + 0) 8)) then _ else advance (write l 8 (l.mem.read64 (get l 1 + 0))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.ldr .W32 .W32 false (.gpr 8) (.Offset (.gpr 1) 0))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 4)
  change v = normal (if (!(r.mem.canRead (get r 1 + 0) 4)) then _ else advance (write r 8 (Tables.low32 r.mem (get r 1 + 0))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225aa0, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 8 (l.mem.read64 (get l 1 + 0)) (Tables.low32 r.mem (get r 1 + 0)) (h.memory.cost layout) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225aa0 = true) f).elim)⟩

theorem stepaa0 (h : Sync P s 0x225aa0 l r) (_g : Guard P s 0x225aa0 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 8) (get l 9))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 8) (get r 9))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225aa4, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 8 (by decide), h.regs 9 (by decide)]))⟩

theorem stepaa4 (h : Sync P s 0x225aa4 l r) (g : Guard P s 0x225aa4 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .EQ l.pstate = false from g) with exitOk
  have el := decode (inst := (.bCond .EQ 972)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .EQ l.pstate then advance l (l.pc + 972) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .EQ 972)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .EQ r.pstate then advance r (r.pc + 972) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [el,er]
  exact ⟨0x225aa8, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225aa8 = true) f).elim)⟩

theorem stepaa8 (h : Sync P s 0x225aa8 l r) (_g : Guard P s 0x225aa8 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 24) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 23) (get l 24))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 24) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 23) (get r 24))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225aac, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 23 (by decide), h.regs 24 (by decide)]))⟩

theorem stepaac (h : Sync P s 0x225aac l r) (_g : Guard P s 0x225aac l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.bCond .NE 12)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .NE l.pstate then advance l (l.pc + 12) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .NE 12)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .NE r.pstate then advance r (r.pc + 12) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  cases e : ConditionHolds .NE l.pstate
  · rw [e] at el er; rw [el,er]
    exact ⟨0x225ab0, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ab0 = true) f).elim)⟩
  · rw [e] at el er; rw [el,er]
    exact ⟨0x225ab8, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ab8 = true) f).elim)⟩

theorem stepab0 (h : Sync P s 0x225ab0 l r) (g : Guard P s 0x225ab0 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 96) ∧ CSR.Disjoint P.work s ((l.sp + 96) + 8) ∧ (l.mem.canRead (l.sp + 96) 8 && l.mem.canRead ((l.sp + 96) + 8) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 96) 8 && r.mem.canRead ((r.sp + 96) + 8) 8) = true from g) with ⟨all,pub0,pub1,okl,alr,okr⟩
  have el := decode (inst := (.ldp .W64 false (.gpr 8) (.gpr 23) (.Offset .sp 96))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 16)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 96) 8 && l.mem.canRead ((l.sp + 96) + 8) 8)) then _ else advance (write (write l 8 (l.mem.read64 (l.sp + 96))) 23 (l.mem.read64 ((l.sp + 96) + 8))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldp .W64 false (.gpr 8) (.gpr 23) (.Offset .sp 96))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 16)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 96) 8 && r.mem.canRead ((r.sp + 96) + 8) 8)) then _ else advance (write (write r 8 (r.mem.read64 (r.sp + 96))) 23 (r.mem.read64 ((r.sp + 96) + 8))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225ab4, by decide, ⟨rfl,rfl,rfl,rfl⟩, ((h.values.put 8 (l.mem.read64 (l.sp + 96)) (r.mem.read64 (r.sp + 96)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).put 23 (l.mem.read64 ((l.sp + 96) + 8)) (r.mem.read64 ((r.sp + 96) + 8)) (by rw [← h.sp]; exact h.memory.load pub1) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ab4 = true) f).elim)⟩

theorem stepab4 (h : Sync P s 0x225ab4 l r) (_g : Guard P s 0x225ab4 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.b 88)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 88) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.b 88)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 88) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b0c, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b0c = true) f).elim)⟩

theorem stepab8 (h : Sync P s 0x225ab8 l r) (g : Guard P s 0x225ab8 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 96) ∧ CSR.Disjoint P.work s ((l.sp + 96) + 8) ∧ (l.mem.canRead (l.sp + 96) 8 && l.mem.canRead ((l.sp + 96) + 8) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 96) 8 && r.mem.canRead ((r.sp + 96) + 8) 8) = true from g) with ⟨all,pub0,pub1,okl,alr,okr⟩
  have el := decode (inst := (.ldp .W64 false (.gpr 8) (.gpr 11) (.Offset .sp 96))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 16)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 96) 8 && l.mem.canRead ((l.sp + 96) + 8) 8)) then _ else advance (write (write l 8 (l.mem.read64 (l.sp + 96))) 11 (l.mem.read64 ((l.sp + 96) + 8))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldp .W64 false (.gpr 8) (.gpr 11) (.Offset .sp 96))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 16)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 96) 8 && r.mem.canRead ((r.sp + 96) + 8) 8)) then _ else advance (write (write r 8 (r.mem.read64 (r.sp + 96))) 11 (r.mem.read64 ((r.sp + 96) + 8))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225abc, by decide, ⟨rfl,rfl,rfl,rfl⟩, ((h.values.put 8 (l.mem.read64 (l.sp + 96)) (r.mem.read64 (r.sp + 96)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).put 11 (l.mem.read64 ((l.sp + 96) + 8)) (r.mem.read64 ((r.sp + 96) + 8)) (by rw [← h.sp]; exact h.memory.load pub1) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225abc = true) f).elim)⟩

theorem stepabc (h : Sync P s 0x225abc l r) (_g : Guard P s 0x225abc l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 8) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 11) (get l 8))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 8) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 11) (get r 8))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225ac0, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 11 (by decide), h.regs 8 (by decide)]))⟩

theorem stepac0 (h : Sync P s 0x225ac0 l r) (_g : Guard P s 0x225ac0 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.condSelect .W64 .CSEL (.gpr 8) (.gpr 11) (.gpr 8) .HI)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 8 (if ConditionHolds .HI l.pstate then get l 11 else get l 8)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.condSelect .W64 .CSEL (.gpr 8) (.gpr 11) (.gpr 8) .HI)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 8 (if ConditionHolds .HI r.pstate then get r 11 else get r 8)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225ac4, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 8 (if ConditionHolds .HI l.pstate then get l 11 else get l 8) (if ConditionHolds .HI r.pstate then get r 11 else get r 8) (by rw [h.regs 11 (by decide), h.regs 8 (by decide), h.ps (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.ps (by decide)]))⟩

theorem stepac4 (h : Sync P s 0x225ac4 l r) (g : Guard P s 0x225ac4 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .CS l.pstate = false from g) with exitOk
  have el := decode (inst := (.bCond .CS 1188)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .CS l.pstate then advance l (l.pc + 1188) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .CS 1188)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .CS r.pstate then advance r (r.pc + 1188) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [el,er]
  exact ⟨0x225ac8, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ac8 = true) f).elim)⟩

theorem stepac8 (h : Sync P s 0x225ac8 l r) (g : Guard P s 0x225ac8 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 80) ∧ (l.mem.canRead (l.sp + 80) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 80) 8) = true from g) with ⟨all,pub0,okl,alr,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 80))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 80) 8)) then _ else advance (write l 9 (l.mem.read64 (l.sp + 80))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 80))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 80) 8)) then _ else advance (write r 9 (r.mem.read64 (r.sp + 80))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225acc, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 9 (l.mem.read64 (l.sp + 80)) (r.mem.read64 (r.sp + 80)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225acc = true) f).elim)⟩

theorem stepacc (h : Sync P s 0x225acc l r) (_g : Guard P s 0x225acc l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .ADD (.gpr 10) (.gpr 9) (.gpr 11) .LSL 3)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 10 ((AddWithCarry64 (get l 9) (get l 11 <<< 3) false).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .ADD (.gpr 10) (.gpr 9) (.gpr 11) .LSL 3)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 10 ((AddWithCarry64 (get r 9) (get r 11 <<< 3) false).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225ad0, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 10 ((AddWithCarry64 (get l 9) (get l 11 <<< 3) false).1) ((AddWithCarry64 (get r 9) (get r 11 <<< 3) false).1) (by rw [h.regs 9 (by decide), h.regs 11 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ad0 = true) f).elim)⟩

theorem stepad0 (h : Sync P s 0x225ad0 l r) (_g : Guard P s 0x225ad0 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.logicalShift .W64 .ORN (.gpr 9) .xzr (.gpr 11) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 9 (0 ||| ~~~(get l 11 <<< 0))) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.logicalShift .W64 .ORN (.gpr 9) .xzr (.gpr 11) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 9 (0 ||| ~~~(get r 11 <<< 0))) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225ad4, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 9 (0 ||| ~~~(get l 11 <<< 0)) (0 ||| ~~~(get r 11 <<< 0)) (by rw [h.regs 11 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ad4 = true) f).elim)⟩

theorem stepad4 (h : Sync P s 0x225ad4 l r) (_g : Guard P s 0x225ad4 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUB (.gpr 11) (.gpr 8) (.gpr 11) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 11 ((AddWithCarry64 (get l 8) (~~~(get l 11 <<< 0)) true).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUB (.gpr 11) (.gpr 8) (.gpr 11) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 11 ((AddWithCarry64 (get r 8) (~~~(get r 11 <<< 0)) true).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225ad8, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 11 ((AddWithCarry64 (get l 8) (~~~(get l 11 <<< 0)) true).1) ((AddWithCarry64 (get r 8) (~~~(get r 11 <<< 0)) true).1) (by rw [h.regs 8 (by decide), h.regs 11 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ad8 = true) f).elim)⟩

theorem stepad8 (h : Sync P s 0x225ad8 l r) (_g : Guard P s 0x225ad8 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 27) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 23) (get l 27))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 27) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 23) (get r 27))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225adc, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 23 (by decide), h.regs 27 (by decide)]))⟩

theorem stepadc (h : Sync P s 0x225adc l r) (g : Guard P s 0x225adc l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show Away (P.layout s) (get l 10) ∧ CSR.PublicWord s P.io (get l 10) ∧ (l.mem.canWrite (get l 10) 8) = true ∧ (r.mem.canWrite (get r 10) 8) = true from g) with ⟨sep0,_out0,okl,okr⟩
  have el := decode (inst := (.str .X64 (.gpr 23) (.PostIndex (.gpr 10) 8))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canWrite _ 8)
  change u = normal (if (!(l.mem.canWrite (get l 10) 8)) then _ else advance (write (l.setMem (l.mem.write64 (get l 10) (get l 23))) 10 (get l 10 + 8)) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.str .X64 (.gpr 23) (.PostIndex (.gpr 10) 8))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canWrite _ 8)
  change v = normal (if (!(r.mem.canWrite (get r 10) 8)) then _ else advance (write (r.setMem (r.mem.write64 (get r 10) (get r 23))) 10 (get r 10 + 8)) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225ae0, by decide, ⟨rfl,rfl,rfl,rfl⟩, ((h.values.store (get l 10) (get r 10) (get l 23) (get r 23) (by rw [h.regs 10 (by decide)]) (by rw [h.regs 23 (by decide)]) sep0).put 10 (get l 10 + 8) (get r 10 + 8) (by rw [h.regs 10 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro; exact h.ps (by decide))⟩

theorem stepae0 (h : Sync P s 0x225ae0 l r) (g : Guard P s 0x225ae0 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .CS l.pstate = false from g) with exitOk
  have el := decode (inst := (.bCond .CS 1140)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .CS l.pstate then advance l (l.pc + 1140) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .CS 1140)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .CS r.pstate then advance r (r.pc + 1140) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [el,er]
  exact ⟨0x225ae4, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ae4 = true) f).elim)⟩

theorem stepae4 (h : Sync P s 0x225ae4 l r) (g : Guard P s 0x225ae4 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show (l.mem.canRead (get l 29 + 18446744073709551512) 8) = true from g) with okl
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 12) (.UnscaledOffset (.gpr 29) 18446744073709551512))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!(l.mem.canRead (get l 29 + 18446744073709551512) 8)) then _ else advance (write l 12 (l.mem.read64 (get l 29 + 18446744073709551512))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .ADD (.gpr 12) (.gpr 21) (.gpr 23) .LSL 3)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 12 ((AddWithCarry64 (get r 21) (get r 23 <<< 3) false).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225ae8, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.drop 12 (l.mem.read64 (get l 29 + 18446744073709551512)) ((AddWithCarry64 (get r 21) (get r 23 <<< 3) false).1)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ae8 = true) f).elim)⟩

theorem stepae8 (h : Sync P s 0x225ae8 l r) (g : Guard P s 0x225ae8 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show (l.mem.canRead (get l 12 + (get l 23 <<< 3)) 8) = true ∧ (∃ k, (P.layout s).live k ∧ (get l 12 + (get l 23 <<< 3)) = (P.layout s).parent k ∧ get r 12 = (P.layout s).packed k ∧ l.mem.read64 ((P.layout s).distance k) ≠ 0xffffffff) ∧ (r.mem.canRead (get r 12 + 4) 4) = true from g) with ⟨okl,layout,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 23) (.RegOffset (.gpr 12) (.gpr 23) .UXTX 3))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!(l.mem.canRead (get l 12 + (get l 23 <<< 3)) 8)) then _ else advance (write l 23 (l.mem.read64 (get l 12 + (get l 23 <<< 3)))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.ldr .W32 .W32 false (.gpr 23) (.Offset (.gpr 12) 4))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 4)
  change v = normal (if (!(r.mem.canRead (get r 12 + 4) 4)) then _ else advance (write r 23 (Tables.low32 r.mem (get r 12 + 4))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225aec, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 23 (l.mem.read64 (get l 12 + (get l 23 <<< 3))) (Tables.low32 r.mem (get r 12 + 4)) (h.memory.parent layout) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225aec = true) f).elim)⟩

theorem stepaec (h : Sync P s 0x225aec l r) (_g : Guard P s 0x225aec l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 24) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 23) (get l 24))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 24) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 23) (get r 24))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225af0, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 23 (by decide), h.regs 24 (by decide)]))⟩

theorem stepaf0 (h : Sync P s 0x225af0 l r) (_g : Guard P s 0x225af0 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.bCond .EQ 20)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .EQ l.pstate then advance l (l.pc + 20) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .EQ 20)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .EQ r.pstate then advance r (r.pc + 20) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  cases e : ConditionHolds .EQ l.pstate
  · rw [e] at el er; rw [el,er]
    exact ⟨0x225af4, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225af4 = true) f).elim)⟩
  · rw [e] at el er; rw [el,er]
    exact ⟨0x225b04, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b04 = true) f).elim)⟩

theorem stepaf4 (h : Sync P s 0x225af4 l r) (_g : Guard P s 0x225af4 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubImm .W64 .SUBS (.gpr 11) (.gpr 11) 1 false)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 11 ((AddWithCarry64 (get l 11)  (~~~1) true).1)) (l.pc + 4) ((AddWithCarry64 (get l 11)  (~~~1) true).2)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubImm .W64 .SUBS (.gpr 11) (.gpr 11) 1 false)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 11 ((AddWithCarry64 (get r 11)  (~~~1) true).1)) (r.pc + 4) ((AddWithCarry64 (get r 11)  (~~~1) true).2)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225af8, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 11 ((AddWithCarry64 (get l 11)  (~~~1) true).1) ((AddWithCarry64 (get r 11)  (~~~1) true).1) (by rw [h.regs 11 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 11 (by decide)]))⟩

theorem stepaf8 (h : Sync P s 0x225af8 l r) (_g : Guard P s 0x225af8 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 9 ((AddWithCarry64 (get l 9)  (~~~1) true).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 1 false)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 9 ((AddWithCarry64 (get r 9)  (~~~1) true).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225afc, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 9 ((AddWithCarry64 (get l 9)  (~~~1) true).1) ((AddWithCarry64 (get r 9)  (~~~1) true).1) (by rw [h.regs 9 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.ps (by decide)]))⟩

theorem stepafc (h : Sync P s 0x225afc l r) (g : Guard P s 0x225afc l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .NE l.pstate = true from g) with exitOk
  have el := decode (inst := (.bCond .NE 18446744073709551580)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .NE l.pstate then advance l (l.pc + 18446744073709551580) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .NE 18446744073709551580)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .NE r.pstate then advance r (r.pc + 18446744073709551580) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [show (0x225afc + 18446744073709551580 : W) = 0x225ad8 by decide] at el er
  rw [el,er]
  exact ⟨0x225ad8, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225ad8 = true) f).elim)⟩

theorem stepb00 (_h : Sync P s 0x225b00 l r) (g : Guard P s 0x225b00 l r)
    (_hl : StepL l u) (_hr : StepR r v) : Next P s u v := by
  exact False.elim g

theorem stepb04 (h : Sync P s 0x225b04 l r) (g : Guard P s 0x225b04 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 96) ∧ (l.mem.canRead (l.sp + 96) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 96) 8) = true from g) with ⟨all,pub0,okl,alr,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 96))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 96) 8)) then _ else advance (write l 8 (l.mem.read64 (l.sp + 96))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 96))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 96) 8)) then _ else advance (write r 8 (r.mem.read64 (r.sp + 96))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b08, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 8 (l.mem.read64 (l.sp + 96)) (r.mem.read64 (r.sp + 96)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b08 = true) f).elim)⟩

theorem stepb08 (h : Sync P s 0x225b08 l r) (_g : Guard P s 0x225b08 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUB (.gpr 23) .xzr (.gpr 9) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 23 ((AddWithCarry64 (0) (~~~(get l 9 <<< 0)) true).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUB (.gpr 23) .xzr (.gpr 9) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 23 ((AddWithCarry64 (0) (~~~(get r 9 <<< 0)) true).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b0c, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 23 ((AddWithCarry64 (0) (~~~(get l 9 <<< 0)) true).1) ((AddWithCarry64 (0) (~~~(get r 9 <<< 0)) true).1) (by rw [h.regs 9 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b0c = true) f).elim)⟩

theorem stepb0c (h : Sync P s 0x225b0c l r) (_g : Guard P s 0x225b0c l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 8) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 23) (get l 8))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 8) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 23) (get r 8))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b10, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 23 (by decide), h.regs 8 (by decide)]))⟩

theorem stepb10 (h : Sync P s 0x225b10 l r) (g : Guard P s 0x225b10 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .CS l.pstate = false from g) with exitOk
  have el := decode (inst := (.bCond .CS 1496)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .CS l.pstate then advance l (l.pc + 1496) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .CS 1496)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .CS r.pstate then advance r (r.pc + 1496) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [el,er]
  exact ⟨0x225b14, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b14 = true) f).elim)⟩

theorem stepb14 (h : Sync P s 0x225b14 l r) (g : Guard P s 0x225b14 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 80) ∧ (l.mem.canRead (l.sp + 80) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 80) 8) = true from g) with ⟨all,pub0,okl,alr,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 80))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 80) 8)) then _ else advance (write l 8 (l.mem.read64 (l.sp + 80))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 80))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 80) 8)) then _ else advance (write r 8 (r.mem.read64 (r.sp + 80))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b18, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 8 (l.mem.read64 (l.sp + 80)) (r.mem.read64 (r.sp + 80)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b18 = true) f).elim)⟩

theorem stepb18 (h : Sync P s 0x225b18 l r) (g : Guard P s 0x225b18 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 64) ∧ (l.mem.canRead (l.sp + 64) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 64) 8) = true from g) with ⟨all,pub0,okl,alr,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 64))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 64) 8)) then _ else advance (write l 9 (l.mem.read64 (l.sp + 64))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 64))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 64) 8)) then _ else advance (write r 9 (r.mem.read64 (r.sp + 64))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b1c, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 9 (l.mem.read64 (l.sp + 64)) (r.mem.read64 (r.sp + 64)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b1c = true) f).elim)⟩

theorem stepb1c (h : Sync P s 0x225b1c l r) (g : Guard P s 0x225b1c l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show Away (P.layout s) (get l 8 + (get l 23 <<< 3)) ∧ CSR.PublicWord s P.io (get l 8 + (get l 23 <<< 3)) ∧ (l.mem.canWrite (get l 8 + (get l 23 <<< 3)) 8) = true ∧ (r.mem.canWrite (get r 8 + (get r 23 <<< 3)) 8) = true from g) with ⟨sep0,_out0,okl,okr⟩
  have el := decode (inst := (.str .X64 (.gpr 24) (.RegOffset (.gpr 8) (.gpr 23) .UXTX 3))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canWrite _ 8)
  change u = normal (if (!(l.mem.canWrite (get l 8 + (get l 23 <<< 3)) 8)) then _ else advance (l.setMem (l.mem.write64 (get l 8 + (get l 23 <<< 3)) (get l 24))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.str .X64 (.gpr 24) (.RegOffset (.gpr 8) (.gpr 23) .UXTX 3))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canWrite _ 8)
  change v = normal (if (!(r.mem.canWrite (get r 8 + (get r 23 <<< 3)) 8)) then _ else advance (r.setMem (r.mem.write64 (get r 8 + (get r 23 <<< 3)) (get r 24))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b20, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.store (get l 8 + (get l 23 <<< 3)) (get r 8 + (get r 23 <<< 3)) (get l 24) (get r 24) (by rw [h.regs 8 (by decide), h.regs 23 (by decide)]) (by rw [h.regs 24 (by decide)]) sep0).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b20 = true) f).elim)⟩

theorem stepb20 (h : Sync P s 0x225b20 l r) (g : Guard P s 0x225b20 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 128) ∧ (l.mem.canRead (l.sp + 128) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 128) 8) = true from g) with ⟨all,pub0,okl,alr,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 128))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 128) 8)) then _ else advance (write l 8 (l.mem.read64 (l.sp + 128))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 128))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 128) 8)) then _ else advance (write r 8 (r.mem.read64 (r.sp + 128))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b24, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 8 (l.mem.read64 (l.sp + 128)) (r.mem.read64 (r.sp + 128)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b24 = true) f).elim)⟩

theorem stepb24 (h : Sync P s 0x225b24 l r) (_g : Guard P s 0x225b24 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.bitfield .W64 .UBFM (.gpr 24) (.gpr 8) 62 61)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 24 (get l 8 <<< 2)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bitfield .W64 .UBFM (.gpr 24) (.gpr 8) 62 61)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 24 (get r 8 <<< 2)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b28, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 24 (get l 8 <<< 2) (get r 8 <<< 2) (by rw [h.regs 8 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b28 = true) f).elim)⟩

theorem stepb28 (h : Sync P s 0x225b28 l r) (_g : Guard P s 0x225b28 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance l (l.pc + 4) (cmp (get l 8) (get l 9))) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 9) .LSL 0)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance r (r.pc + 4) (cmp (get r 8) (get r 9))) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b2c, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro; dsimp only [normal,advance]; exact (by rw [h.regs 8 (by decide), h.regs 9 (by decide)]))⟩

theorem stepb2c (h : Sync P s 0x225b2c l r) (g : Guard P s 0x225b2c l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show ConditionHolds .EQ l.pstate = false from g) with exitOk
  have el := decode (inst := (.bCond .EQ 1452)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (if ConditionHolds .EQ l.pstate then advance l (l.pc + 1452) l.pstate else advance l (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.bCond .EQ 1452)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (if ConditionHolds .EQ r.pstate then advance r (r.pc + 1452) r.pstate else advance r (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [← h.ps (by decide)] at er
  rw [exitOk] at el er
  rw [el,er]
  exact ⟨0x225b30, by decide, ⟨rfl,rfl,rfl,rfl⟩, h.values.next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b30 = true) f).elim)⟩

theorem stepb30 (h : Sync P s 0x225b30 l r) (g : Guard P s 0x225b30 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show l.spAligned = true ∧ CSR.Disjoint P.work s (l.sp + 72) ∧ (l.mem.canRead (l.sp + 72) 8) = true ∧ r.spAligned = true ∧ (r.mem.canRead (r.sp + 72) 8) = true from g) with ⟨all,pub0,okl,alr,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 72))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!l.spAligned) then _ else if (!(l.mem.canRead (l.sp + 72) 8)) then _ else advance (write l 9 (l.mem.read64 (l.sp + 72))) (l.pc + 4) (l.pstate)) at el
  rw [all, okl, h.pcL] at el
  have er := decode (inst := (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 72))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change v = normal (if (!r.spAligned) then _ else if (!(r.mem.canRead (r.sp + 72) 8)) then _ else advance (write r 9 (r.mem.read64 (r.sp + 72))) (r.pc + 4) (r.pstate)) at er
  rw [alr, okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b34, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 9 (l.mem.read64 (l.sp + 72)) (r.mem.read64 (r.sp + 72)) (by rw [← h.sp]; exact h.memory.load pub0) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b34 = true) f).elim)⟩

theorem stepb34 (h : Sync P s 0x225b34 l r) (g : Guard P s 0x225b34 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show (l.mem.canRead (get l 1 + 0) 8) = true ∧ (∃ k, (P.layout s).live k ∧ (get l 1 + 0) = (P.layout s).distance k ∧ (get r 1 + 0) = (P.layout s).packed k) ∧ (r.mem.canRead (get r 1 + 0) 4) = true from g) with ⟨okl,layout,okr⟩
  have el := decode (inst := (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 1) 0))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canRead _ 8)
  change u = normal (if (!(l.mem.canRead (get l 1 + 0) 8)) then _ else advance (write l 8 (l.mem.read64 (get l 1 + 0))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.ldr .W32 .W32 false (.gpr 8) (.Offset (.gpr 1) 0))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canRead _ 4)
  change v = normal (if (!(r.mem.canRead (get r 1 + 0) 4)) then _ else advance (write r 8 (Tables.low32 r.mem (get r 1 + 0))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b38, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 8 (l.mem.read64 (get l 1 + 0)) (Tables.low32 r.mem (get r 1 + 0)) (h.memory.cost layout) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b38 = true) f).elim)⟩

theorem stepb38 (h : Sync P s 0x225b38 l r) (_g : Guard P s 0x225b38 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 1 false)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 23 ((AddWithCarry64 (get l 23)  1 false).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 1 false)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 23 ((AddWithCarry64 (get r 23)  1 false).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b3c, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 23 ((AddWithCarry64 (get l 23)  1 false).1) ((AddWithCarry64 (get r 23)  1 false).1) (by rw [h.regs 23 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b3c = true) f).elim)⟩

theorem stepb3c (h : Sync P s 0x225b3c l r) (_g : Guard P s 0x225b3c l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  have el := decode (inst := (.addSubShift .W64 .ADD (.gpr 19) (.gpr 9) (.gpr 24) .LSL 3)) hl h.pcL (by decide +kernel) (by trivial)
  change u = normal (advance (write l 19 ((AddWithCarry64 (get l 9) (get l 24 <<< 3) false).1)) (l.pc + 4) (l.pstate)) at el
  rw [h.pcL] at el
  have er := decode (inst := (.addSubShift .W64 .ADD (.gpr 19) (.gpr 9) (.gpr 24) .LSL 3)) hr h.pcR (by decide +kernel) (by trivial)
  change v = normal (advance (write r 19 ((AddWithCarry64 (get r 9) (get r 24 <<< 3) false).1)) (r.pc + 4) (r.pstate)) at er
  rw [h.pcR] at er
  rw [el,er]
  exact ⟨0x225b40, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.put 19 ((AddWithCarry64 (get l 9) (get l 24 <<< 3) false).1) ((AddWithCarry64 (get r 9) (get r 24 <<< 3) false).1) (by rw [h.regs 9 (by decide), h.regs 24 (by decide)]) (by decide)).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b40 = true) f).elim)⟩

theorem stepb40 (h : Sync P s 0x225b40 l r) (g : Guard P s 0x225b40 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show Away (P.layout s) (get l 19 + 0) ∧ CSR.PublicWord s P.io (get l 19 + 0) ∧ Away (P.layout s) ((get l 19 + 0) + 8) ∧ CSR.PublicWord s P.io ((get l 19 + 0) + 8) ∧ (l.mem.canWrite (get l 19 + 0) 8 && l.mem.canWrite ((get l 19 + 0) + 8) 8) = true ∧ (r.mem.canWrite (get r 19 + 0) 8 && r.mem.canWrite ((get r 19 + 0) + 8) 8) = true from g) with ⟨sep0,_out0,sep1,_out1,okl,okr⟩
  have el := decode (inst := (.stp .W64 (.gpr 8) (.gpr 23) (.Offset (.gpr 19) 0))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canWrite _ 16)
  change u = normal (if (!(l.mem.canWrite (get l 19 + 0) 8 && l.mem.canWrite ((get l 19 + 0) + 8) 8)) then _ else advance (l.setMem ((l.mem.write64 (get l 19 + 0) (get l 8)).write64 ((get l 19 + 0) + 8) (get l 23))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.stp .W64 (.gpr 8) (.gpr 23) (.Offset (.gpr 19) 0))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canWrite _ 16)
  change v = normal (if (!(r.mem.canWrite (get r 19 + 0) 8 && r.mem.canWrite ((get r 19 + 0) + 8) 8)) then _ else advance (r.setMem ((r.mem.write64 (get r 19 + 0) (get r 8)).write64 ((get r 19 + 0) + 8) (get r 23))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b44, by decide, ⟨rfl,rfl,rfl,rfl⟩, ((h.values.store (get l 19 + 0) (get r 19 + 0) (get l 8) (get r 8) (by rw [h.regs 19 (by decide)]) (by rw [h.regs 8 (by decide)]) sep0).store ((get l 19 + 0) + 8) ((get r 19 + 0) + 8) (get l 23) (get r 23) (by rw [h.regs 19 (by decide)]) (by rw [h.regs 23 (by decide)]) sep1).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b44 = true) f).elim)⟩

theorem stepb44 (h : Sync P s 0x225b44 l r) (g : Guard P s 0x225b44 l r)
    (hl : StepL l u) (hr : StepR r v) : Next P s u v := by
  rcases (show Away (P.layout s) (get l 19 + 16) ∧ CSR.PublicWord s P.io (get l 19 + 16) ∧ (l.mem.canWrite (get l 19 + 16) 8) = true ∧ (r.mem.canWrite (get r 19 + 16) 8) = true from g) with ⟨sep0,_out0,okl,okr⟩
  have el := decode (inst := (.str .X64 (.gpr 15) (.Offset (.gpr 19) 16))) hl h.pcL (by decide +kernel) (Machine.Perm.top_canWrite _ 8)
  change u = normal (if (!(l.mem.canWrite (get l 19 + 16) 8)) then _ else advance (l.setMem (l.mem.write64 (get l 19 + 16) (get l 15))) (l.pc + 4) (l.pstate)) at el
  rw [okl, h.pcL] at el
  have er := decode (inst := (.str .X64 (.gpr 15) (.Offset (.gpr 19) 16))) hr h.pcR (by decide +kernel) (Machine.Perm.top_canWrite _ 8)
  change v = normal (if (!(r.mem.canWrite (get r 19 + 16) 8)) then _ else advance (r.setMem (r.mem.write64 (get r 19 + 16) (get r 15))) (r.pc + 4) (r.pstate)) at er
  rw [okr, h.pcR] at er
  rw [el,er]
  exact ⟨0x225b48, by decide, ⟨rfl,rfl,rfl,rfl⟩, (h.values.store (get l 19 + 16) (get r 19 + 16) (get l 15) (get r 15) (by rw [h.regs 19 (by decide)]) (by rw [h.regs 15 (by decide)]) sep0).next _ _ _ (by decide +kernel) (by intro f; exact ((by decide : ¬ flags 0x225b48 = true) f).elim)⟩

end London.Query.Output
