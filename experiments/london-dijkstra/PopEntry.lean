import PopQuad
namespace London.Pop
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev count (s : State) := s.regs.read 10
def I (s : State) (pc : W) (f : PState) := {s with pc, pstate := f, status := .Running}
def root (s : State) := s.mem.read64 (base s + 8)
def loaded (s : State) :=
  (s.writeReg64 (.gpr 8) (root s)).writeReg64 (.gpr 9) (key s s.mem (count s))
def basis (s : State) := (loaded s).writeReg64 (.gpr 21) (count s - 1)

variable {s : State} {m : Memory} {f : PState} {a j c d e z p q r t u : W}

theorem normalize (s : State) (pc : W) (f : PState) :
    I s pc f = S s pc f s.mem (s.regs.read 10) (s.regs.read 11) (s.regs.read 12)
      (s.regs.read 13) (s.regs.read 14) (s.regs.read 0) (s.regs.read 1) (s.regs.read 2)
      (s.regs.read 3) (s.regs.read 4) (s.regs.read 19) := by
  have e : (fun k : BitVec 5 => if k = 10 then s.regs.read 10 else if k = 11 then s.regs.read 11 else
             if k = 12 then s.regs.read 12 else if k = 13 then s.regs.read 13 else
             if k = 14 then s.regs.read 14 else if k = 0 then s.regs.read 0 else
             if k = 1 then s.regs.read 1 else if k = 2 then s.regs.read 2 else
             if k = 3 then s.regs.read 3 else if k = 4 then s.regs.read 4 else
             if k = 19 then s.regs.read 19 else s.regs.read k) = s.regs.regs := by
    funext k
    repeat' first | split | subst k | rfl
  unfold S
  rw [e]
  rfl

theorem enter {code : Code} (cap : count s < len s)
    (rd1 : s.mem.canRead (base s+8) 8 = true)
    (rd2 : s.mem.canRead (addr s (count s)) 8 = true)
    (h0 : instrAt code 0x22587c = some (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 26) .LSL 0))
    (h1 : instrAt code 0x225880 = some (.bCond .CS 0x690))
    (h2 : instrAt code 0x225884 = some (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 22) 8)))
    (h3 : instrAt code 0x225888 = some (.ldr .W64 .X64 false (.gpr 9)
      (.RegOffset (.gpr 22) (.gpr 10) .UXTX 3))) :
    Go code (I s 0x22587c f) (I (loaded s) 0x22588c (cmp (count s) (len s))) := by
  let g := cmp (count s) (len s)
  apply Go.trans (v := I s 0x225880 g)
  · exact single _ (by change D.mem 0x22587c; decide) rfl rfl h0 trivial rfl
  apply Go.trans (v := I s 0x225884 g)
  · refine single _ (by change D.mem 0x225880; decide) rfl rfl h1 trivial ?_
    change (if ConditionHolds .CS (cmp (count s) (len s)) then _ else _) = _
    simp only [carry,cap,not_true,↓reduceIte]
    rfl
  apply Go.trans (v := I (s.writeReg64 (.gpr 8) (root s)) 0x225888 g)
  · refine single _ (by change D.mem 0x225884; decide) rfl rfl h2 (Machine.Perm.top_canRead _ 8) ?_
    change (if (!s.mem.canRead (base s+8) 8) then _ else _) = _
    rw [rd1]; rfl
  · refine single _ (by change D.mem 0x225888; decide) rfl rfl h3 (Machine.Perm.top_canRead _ 8) ?_
    change (if (!s.mem.canRead (addr s (count s)) 8) then _ else _) = _
    rw [rd2]; rfl

theorem decB : Go orig (I (loaded s) 0x22588c f)
    (I (basis s) 0x225894 (cmp (count s) 3)) := by
  apply Go.trans (v := I (loaded s) 0x225890 (cmp (count s) 3))
  · exact single (.addSubImm .W64 .SUBS .xzr (.gpr 10) 3 false)
      (by change D.mem 0x22588c; decide) rfl rfl (by change instrAt orig 0x22588c = _; decide +kernel) trivial rfl
  · refine single (.addSubImm .W64 .SUB (.gpr 21) (.gpr 10) 1 false)
      (by change D.mem 0x225890; decide) rfl rfl (by change instrAt orig 0x225890 = _; decide +kernel) trivial ?_
    change I ((loaded s).writeReg64 (.gpr 21) (AddWithCarry64 (count s) (~~~1) true).1) _ _ = _
    rw [Rel.awc64_sub]; rfl

theorem decQ : Go opt (I (loaded s) 0x22588c f) (I (basis s) 0x225890 f) := by
  refine single (.addSubImm .W64 .SUB (.gpr 21) (.gpr 10) 1 false)
    (by change D.mem 0x22588c; decide) rfl rfl (by change instrAt opt 0x22588c = _; decide +kernel) trivial ?_
  change I ((loaded s).writeReg64 (.gpr 21) (AddWithCarry64 (count s) (~~~1) true).1) _ _ = _
  rw [Rel.awc64_sub]; rfl

theorem dispatch : Go orig (S s 0x225894 f m a j c d e z p q r t u)
    (S s (if ConditionHolds .CS f then 0x2258a0 else 0x225898) f m a j c d e z p q r t u) := by
  refine single (.bCond .CS 12) (by change D.mem 0x225894; decide) rfl rfl
    (by change instrAt orig 0x225894 = _; decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem skip : Go orig (S s 0x22589c f m a j c d e z p q r t u)
    (S s 0x225900 f m a j c d e z p q r t u) := by
  exact single (.b 100) (by change D.mem 0x22589c; decide) rfl rfl
    (by change instrAt orig 0x22589c = _; decide +kernel) trivial rfl

theorem init225890 : Go opt (S s 0x225890 f m a j c d e z p q r t u)
    (S s 0x225894 f m 1 j c d e z p q r t u) := by
  refine single (.moveWide .W64 .MOVZ (.gpr 10) 1 0)
    (by change D.mem 0x225890; decide) rfl rfl
    (by change instrAt opt 0x225890 = _; decide +kernel) trivial ?_
  change ((S s 0x225890 f m a j c d e z p q r t u).writeReg64 (.gpr 10) 1).advancePC = _
  rw [put10]; rfl

theorem init225898 : Go orig (S s 0x225898 f m a j c d e z p q r t u)
    (S s 0x22589c f m 1 j c d e z p q r t u) := by
  refine single (.moveWide .W32 .MOVZ (.gpr 10) 1 0)
    (by change D.mem 0x225898; decide) rfl rfl
    (by change instrAt orig 0x225898 = _; decide +kernel) trivial ?_
  change ((S s 0x225898 f m a j c d e z p q r t u).writeReg64 (.gpr 10) 1).advancePC = _
  rw [put10]; rfl

theorem init2258a0 : Go orig (S s 0x2258a0 f m a j c d e z p q r t u)
    (S s 0x2258a4 f m a j 2 d e z p q r t u) := by
  refine single (.moveWide .W32 .MOVZ (.gpr 12) 2 0)
    (by change D.mem 0x2258a0; decide) rfl rfl
    (by change instrAt orig 0x2258a0 = _; decide +kernel) trivial ?_
  change ((S s 0x2258a0 f m a j c d e z p q r t u).writeReg64 (.gpr 12) 2).advancePC = _
  rw [put12]; rfl

theorem init2258a4 : Go orig (S s 0x2258a4 f m a j c d e z p q r t u)
    (S s 0x2258a8 f m a 1 c d e z p q r t u) := by
  refine single (.moveWide .W32 .MOVZ (.gpr 11) 1 0)
    (by change D.mem 0x2258a4; decide) rfl rfl
    (by change instrAt orig 0x2258a4 = _; decide +kernel) trivial ?_
  change ((S s 0x2258a4 f m a j c d e z p q r t u).writeReg64 (.gpr 11) 1).advancePC = _
  rw [put11]; rfl

end London.Pop
