import PushEquiv
import Search
namespace London.Relax
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def DB : Dom := [(0x225a04,44)]
def DQ : Dom := [(0x2259fc,32)]
def rust : Code := ⟨0x225a04, #[
  0xf85a03ad#32, 0x8b4a838a#32, 0xf86b79ac#32, 0xeb0c015f#32,
  0x54fffe22#32, 0xf85983ac#32, 0x910006b5#32, 0xf82b79aa#32,
  0xaa0a816a#32, 0xf1000abf#32, 0xf82b7993#32]⟩
def packed : Code := ⟨0x2259fc, #[
  0xf86b79ac#32, 0x8b4a838a#32, 0xeb2c415f#32, 0x54000282#32,
  0xaa13814c#32, 0x910006b5#32, 0xf82b79ac#32, 0xaa0a816a#32]⟩

def R (s : State) (pc : W) (f : PState) (m : Memory) (a c d b : W) : State :=
  {s with pc, pstate := f, mem := m, status := .Running
          regs := ⟨fun k => if k = 10 then a else if k = 12 then c else if k = 13 then d
                           else if k = 21 then b else s.regs.read k⟩}

abbrev node (s : State) := s.regs.read 11
abbrev parent (s : State) := s.regs.read 19
abbrev dist (s : State) := s.regs.read 28
abbrev slot (s : State) (ptr : W) := ptr + (node s <<< 3)
abbrev costSlot (s : State) := s.regs.read 29 + 0xffffffffffffffa0
abbrev prevSlot (s : State) := s.regs.read 29 + 0xffffffffffffff98
abbrev candidate (s : State) := dist s + (count s >>> 32)
abbrev newKey (s : State) := node s ||| (candidate s <<< 32)
abbrev update (s : State) := candidate s ||| (parent s <<< 32)

variable {s : State} {pc a c d b v : W} {m : Memory} {f : PState}

theorem put10 :
    (R s pc f m a c d b).writeReg64 (.gpr 10) v = R s pc f m v c d b := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 10#5 <;> simp [hw]

theorem put12 :
    (R s pc f m a c d b).writeReg64 (.gpr 12) v = R s pc f m a v d b := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 12#5 <;> simp [hw]

theorem put13 :
    (R s pc f m a c d b).writeReg64 (.gpr 13) v = R s pc f m a c v b := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 13#5 <;> simp [hw]

theorem put21 :
    (R s pc f m a c d b).writeReg64 (.gpr 21) v = R s pc f m a c d v := by
  simp only [State.writeReg64,R,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 21#5 <;> simp [hw]
theorem Ba04 (h : m.canRead (costSlot s) 8 = true) : Steps DB rust (R s 0x225a04 f m a c d b)
    (R s 0x225a08 f m a c (m.read64 (costSlot s)) b) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 13) (.UnscaledOffset (.gpr 29) 0xffffffffffffffa0))
    (by change DB.mem 0x225a04; decide) rfl rfl
    (by change instrAt rust 0x225a04 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (costSlot s) 8) then _ else ((R s 0x225a04 f m a c d b).writeReg64 (.gpr 13) (m.read64 (costSlot s))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put13]
  rfl

theorem Ba08 : Steps DB rust (R s 0x225a08 f m a c d b)
    (R s 0x225a0c f m (dist s + (a >>> 32)) c d b) := by
  refine Push.single (.addSubShift .W64 .ADD (.gpr 10) (.gpr 28) (.gpr 10) .LSR 32)
    (by change DB.mem 0x225a08; decide) rfl rfl
    (by change instrAt rust 0x225a08 = _; decide +kernel) trivial ?_
  change ((R s 0x225a08 f m a c d b).writeReg64 (.gpr 10) (AddWithCarry64 (dist s) (a >>> 32) false).1).advancePC = _
  simp only [plus, put10]
  rfl

theorem Ba0c (h : m.canRead (slot s d) 8 = true) : Steps DB rust (R s 0x225a0c f m a c d b)
    (R s 0x225a10 f m a (m.read64 (slot s d)) d b) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 12) (.RegOffset (.gpr 13) (.gpr 11) .UXTX 3))
    (by change DB.mem 0x225a0c; decide) rfl rfl
    (by change instrAt rust 0x225a0c = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (slot s d) 8) then _ else ((R s 0x225a0c f m a c d b).writeReg64 (.gpr 12) (m.read64 (slot s d))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put12]
  rfl

theorem Ba10 : Steps DB rust (R s 0x225a10 f m a c d b)
    (R s 0x225a14 (cmp a c) m a c d b) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 12) .LSL 0)
    (by change DB.mem 0x225a10; decide) rfl rfl
    (by change instrAt rust 0x225a10 = _; decide +kernel) trivial ?_
  rfl

theorem Ba14 : Steps DB rust (R s 0x225a14 f m a c d b)
    (R s (if ConditionHolds .CS f then 0x2259d8 else 0x225a18) f m a c d b) := by
  refine Push.single (.bCond .CS 0xffffffffffffffc4)
    (by change DB.mem 0x225a14; decide) rfl rfl
    (by change instrAt rust 0x225a14 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split
  · change R s (0x225a14 + 0xffffffffffffffc4) f m a c d b = _
    rw [show (0x225a14 + 0xffffffffffffffc4 : W) = 0x2259d8 by decide]
  · rfl

theorem Ba18 (h : m.canRead (prevSlot s) 8 = true) : Steps DB rust (R s 0x225a18 f m a c d b)
    (R s 0x225a1c f m a (m.read64 (prevSlot s)) d b) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 12) (.UnscaledOffset (.gpr 29) 0xffffffffffffff98))
    (by change DB.mem 0x225a18; decide) rfl rfl
    (by change instrAt rust 0x225a18 = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (prevSlot s) 8) then _ else ((R s 0x225a18 f m a c d b).writeReg64 (.gpr 12) (m.read64 (prevSlot s))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put12]
  rfl

theorem Ba1c : Steps DB rust (R s 0x225a1c f m a c d b)
    (R s 0x225a20 f m a c d (b+1)) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false)
    (by change DB.mem 0x225a1c; decide) rfl rfl
    (by change instrAt rust 0x225a1c = _; decide +kernel) trivial ?_
  change ((R s 0x225a1c f m a c d b).writeReg64 (.gpr 21) (AddWithCarry64 b 1 false).1).advancePC = _
  simp only [plus, put21]
  rfl

theorem Ba20 (h : m.canWrite (slot s d) 8 = true) : Steps DB rust (R s 0x225a20 f m a c d b)
    (R s 0x225a24 f (m.write64 (slot s d) a) a c d b) := by
  refine Push.single (.str .X64 (.gpr 10) (.RegOffset (.gpr 13) (.gpr 11) .UXTX 3))
    (by change DB.mem 0x225a20; decide) rfl rfl
    (by change instrAt rust 0x225a20 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (slot s d) 8) then _ else _) = _
  rw [h]; rfl

theorem Ba24 : Steps DB rust (R s 0x225a24 f m a c d b)
    (R s 0x225a28 f m (node s ||| (a <<< 32)) c d b) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 10) (.gpr 11) (.gpr 10) .LSL 32)
    (by change DB.mem 0x225a24; decide) rfl rfl
    (by change instrAt rust 0x225a24 = _; decide +kernel) trivial ?_
  change ((R s 0x225a24 f m a c d b).writeReg64 (.gpr 10) (node s ||| (a <<< 32))).advancePC = _
  simp only [put10]
  rfl

theorem Ba28 : Steps DB rust (R s 0x225a28 f m a c d b)
    (R s 0x225a2c (cmp b 2) m a c d b) := by
  refine Push.single (.addSubImm .W64 .SUBS .xzr (.gpr 21) 2 false)
    (by change DB.mem 0x225a28; decide) rfl rfl
    (by change instrAt rust 0x225a28 = _; decide +kernel) trivial ?_
  rfl

theorem Ba2c (h : m.canWrite (slot s c) 8 = true) : Steps DB rust (R s 0x225a2c f m a c d b)
    (R s 0x225a30 f (m.write64 (slot s c) (parent s)) a c d b) := by
  refine Push.single (.str .X64 (.gpr 19) (.RegOffset (.gpr 12) (.gpr 11) .UXTX 3))
    (by change DB.mem 0x225a2c; decide) rfl rfl
    (by change instrAt rust 0x225a2c = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (slot s c) 8) then _ else _) = _
  rw [h]; rfl

theorem Q9fc (h : m.canRead (slot s d) 8 = true) : Steps DQ packed (R s 0x2259fc f m a c d b)
    (R s 0x225a00 f m a (m.read64 (slot s d)) d b) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 12) (.RegOffset (.gpr 13) (.gpr 11) .UXTX 3))
    (by change DQ.mem 0x2259fc; decide) rfl rfl
    (by change instrAt packed 0x2259fc = _; decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!m.canRead (slot s d) 8) then _ else ((R s 0x2259fc f m a c d b).writeReg64 (.gpr 12) (m.read64 (slot s d))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put12]
  rfl

theorem Qa00 : Steps DQ packed (R s 0x225a00 f m a c d b)
    (R s 0x225a04 f m (dist s + (a >>> 32)) c d b) := by
  refine Push.single (.addSubShift .W64 .ADD (.gpr 10) (.gpr 28) (.gpr 10) .LSR 32)
    (by change DQ.mem 0x225a00; decide) rfl rfl
    (by change instrAt packed 0x225a00 = _; decide +kernel) trivial ?_
  change ((R s 0x225a00 f m a c d b).writeReg64 (.gpr 10) (AddWithCarry64 (dist s) (a >>> 32) false).1).advancePC = _
  simp only [plus, put10]
  rfl

theorem Qa04 : Steps DQ packed (R s 0x225a04 f m a c d b)
    (R s 0x225a08 (cmp a (Pop.w32 c)) m a c d b) := by
  refine Push.single (.addSubExt .W64 .SUBS .xzr (.gpr 10) (.gpr 12) .UXTW 0)
    (by change DQ.mem 0x225a04; decide) rfl rfl
    (by change instrAt packed 0x225a04 = _; decide +kernel) trivial ?_
  rfl

theorem Qa08 : Steps DQ packed (R s 0x225a08 f m a c d b)
    (R s (if ConditionHolds .CS f then 0x225a58 else 0x225a0c) f m a c d b) := by
  refine Push.single (.bCond .CS 0x50)
    (by change DQ.mem 0x225a08; decide) rfl rfl
    (by change instrAt packed 0x225a08 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem Qa0c : Steps DQ packed (R s 0x225a0c f m a c d b)
    (R s 0x225a10 f m a (a ||| (parent s <<< 32)) d b) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 12) (.gpr 10) (.gpr 19) .LSL 32)
    (by change DQ.mem 0x225a0c; decide) rfl rfl
    (by change instrAt packed 0x225a0c = _; decide +kernel) trivial ?_
  change ((R s 0x225a0c f m a c d b).writeReg64 (.gpr 12) (a ||| (parent s <<< 32))).advancePC = _
  simp only [put12]
  rfl

theorem Qa10 : Steps DQ packed (R s 0x225a10 f m a c d b)
    (R s 0x225a14 f m a c d (b+1)) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false)
    (by change DQ.mem 0x225a10; decide) rfl rfl
    (by change instrAt packed 0x225a10 = _; decide +kernel) trivial ?_
  change ((R s 0x225a10 f m a c d b).writeReg64 (.gpr 21) (AddWithCarry64 b 1 false).1).advancePC = _
  simp only [plus, put21]
  rfl

theorem Qa14 (h : m.canWrite (slot s d) 8 = true) : Steps DQ packed (R s 0x225a14 f m a c d b)
    (R s 0x225a18 f (m.write64 (slot s d) c) a c d b) := by
  refine Push.single (.str .X64 (.gpr 12) (.RegOffset (.gpr 13) (.gpr 11) .UXTX 3))
    (by change DQ.mem 0x225a14; decide) rfl rfl
    (by change instrAt packed 0x225a14 = _; decide +kernel) (Machine.Perm.top_canWrite _ 8) ?_
  change (if (!m.canWrite (slot s d) 8) then _ else _) = _
  rw [h]; rfl

theorem Qa18 : Steps DQ packed (R s 0x225a18 f m a c d b)
    (R s 0x225a1c f m (node s ||| (a <<< 32)) c d b) := by
  refine Push.single (.logicalShift .W64 .ORR (.gpr 10) (.gpr 11) (.gpr 10) .LSL 32)
    (by change DQ.mem 0x225a18; decide) rfl rfl
    (by change instrAt packed 0x225a18 = _; decide +kernel) trivial ?_
  change ((R s 0x225a18 f m a c d b).writeReg64 (.gpr 10) (node s ||| (a <<< 32))).advancePC = _
  simp only [put10]
  rfl

end London.Relax
