import CSRRegion
namespace London.Search
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def filterD : Dom := [(0x225910,40),(0x2259a0,36)]
def code (quad : Bool) := if quad then Tables.packed else Tables.rust
def T (s : State) (pc : W) (f : PState) (x y t z : W) : State :=
  {s with pc, pstate := f, status := .Running
          regs := ⟨fun k => if k = 8 then x else if k = 9 then y else if k = 15 then t else
             if k = 28 then z else s.regs.read k⟩}
abbrev node (s : State) := s.regs.read 19
abbrev dst (s : State) := s.regs.read 23
abbrev settled (s : State) := s.regs.read 15
abbrev cost (s : State) := s.mem.read64 (Relax.costSlot s)
abbrev record (s : State) := s.mem.read64 (Tables.atNode s (cost s))
abbrev flag (s : State) := s.mem.read64 (Tables.off s 0xffffffffffffff88)
abbrev du (s : State) := s.regs.read 8 >>> 32
abbrev index (s : State) := node s + 4
abbrev start (s : State) (pc : W) := T s pc s.pstate (s.regs.read 8) (s.regs.read 9)
  (settled s) (s.regs.read 28)

variable {s : State} {pc x y t z v : W} {f : PState} {quad : Bool}
theorem normal (pcEq : s.pc = pc) (live : s.status = .Running) : start s pc = s := by
  have e : (fun k : BitVec 5 => if k = 8 then s.regs.read 8 else if k = 9 then s.regs.read 9 else
      if k = 15 then settled s else if k = 28 then s.regs.read 28 else s.regs.read k) = s.regs.regs := by
    funext k
    repeat' first | split | subst k | rfl
  unfold start T
  rw [e,← pcEq,← live]

theorem put8 : (T s pc f x y t z).writeReg64 (.gpr 8) v =
    T s pc f v y t z := by
  simp only [State.writeReg64,T,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 8#5 <;> simp [hw]

theorem put9 : (T s pc f x y t z).writeReg64 (.gpr 9) v =
    T s pc f x v t z := by
  simp only [State.writeReg64,T,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 9#5 <;> simp [hw]

theorem put15 : (T s pc f x y t z).writeReg64 (.gpr 15) v =
    T s pc f x y v z := by
  simp only [State.writeReg64,T,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 15#5 <;> simp [hw]

theorem put28 : (T s pc f x y t z).writeReg64 (.gpr 28) v =
    T s pc f x y t v := by
  simp only [State.writeReg64,T,RegFile.write]
  simp
  <;> funext w <;> by_cases hw : w = 28#5 <;> simp [hw]

theorem step910 : Steps filterD (code quad) (T s 0x225910 f x y t z)
    (T s 0x225914 (cmp (node s) (CSR.nodes s)) x y t z) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 19) (.gpr 27) .LSL 0)
    (by change filterD.mem 0x225910; decide) rfl rfl
    (by change instrAt (code quad) 0x225910 = _; cases quad <;> decide +kernel) trivial ?_
  rfl

theorem step914 : Steps filterD (code quad) (T s 0x225914 f x y t z)
    (T s (if ConditionHolds .CS f then 0x225f28 else 0x225918) f x y t z) := by
  refine Push.single (.bCond .CS 0x614)
    (by change filterD.mem 0x225914; decide) rfl rfl
    (by change instrAt (code quad) 0x225914 = _; cases quad <;> decide +kernel) trivial ?_
  change (if ConditionHolds .CS f then _ else _) = _
  split <;> rfl

theorem step918 : Steps filterD (code quad) (T s 0x225918 f x y t z)
    (T s 0x22591c f x y t (x >>> 32)) := by
  refine Push.single (.bitfield .W64 .UBFM (.gpr 28) (.gpr 8) 32 63)
    (by change filterD.mem 0x225918; decide) rfl rfl
    (by change instrAt (code quad) 0x225918 = _; cases quad <;> decide +kernel) trivial ?_
  change ((T s 0x225918 f x y t z).writeReg64 (.gpr 28) (x >>> 32)).advancePC = _
  simp only [put28]
  rfl

theorem step91c (h : s.mem.canRead (Relax.costSlot s) 8 = true) : Steps filterD (code quad) (T s 0x22591c f x y t z)
    (T s 0x225920 f (s.mem.read64 (Relax.costSlot s)) y t z) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 29) 0xffffffffffffffa0))
    (by change filterD.mem 0x22591c; decide) rfl rfl
    (by change instrAt (code quad) 0x22591c = _; cases quad <;> decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (Relax.costSlot s) 8) then _ else ((T s 0x22591c f x y t z).writeReg64 (.gpr 8) (s.mem.read64 (Relax.costSlot s))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem step920 (h : s.mem.canRead (Tables.atNode s x) 8 = true) : Steps filterD (code quad) (T s 0x225920 f x y t z)
    (T s 0x225924 f (s.mem.read64 (Tables.atNode s x)) y t z) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.RegOffset (.gpr 8) (.gpr 19) .UXTX 3))
    (by change filterD.mem 0x225920; decide) rfl rfl
    (by change instrAt (code quad) 0x225920 = _; cases quad <;> decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (Tables.atNode s x) 8) then _ else ((T s 0x225920 f x y t z).writeReg64 (.gpr 8) (s.mem.read64 (Tables.atNode s x))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem old924 : Steps filterD (code false) (T s 0x225924 f x y t z)
    (T s 0x225928 (cmp x z) x y t z) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 28) .LSL 0)
    (by change filterD.mem 0x225924; decide) rfl rfl
    (by change instrAt (code false) 0x225924 = _; decide +kernel) trivial ?_
  rfl

theorem new924 : Steps filterD (code true) (T s 0x225924 f x y t z)
    (T s 0x225928 (cmp z (Pop.w32 x)) x y t z) := by
  refine Push.single (.addSubExt .W64 .SUBS .xzr (.gpr 28) (.gpr 8) .UXTW 0)
    (by change filterD.mem 0x225924; decide) rfl rfl
    (by change instrAt (code true) 0x225924 = _; decide +kernel) trivial ?_
  rfl

theorem step928 : Steps filterD (code quad) (T s 0x225928 f x y t z)
    (T s (if ConditionHolds .NE f then 0x225870 else 0x22592c) f x y t z) := by
  refine Push.single (.bCond .NE 0xffffffffffffff48)
    (by change filterD.mem 0x225928; decide) rfl rfl
    (by change instrAt (code quad) 0x225928 = _; cases quad <;> decide +kernel) trivial ?_
  change (if ConditionHolds .NE f then _ else _) = _
  split
  · change T s (0x225928 + 0xffffffffffffff48) f x y t z = _
    rw [show (0x225928 + 0xffffffffffffff48 : W) = 0x225870 by decide]
  · rfl

theorem step92c (h : s.mem.canRead (Tables.off s 0xffffffffffffff88) 8 = true) : Steps filterD (code quad) (T s 0x22592c f x y t z)
    (T s 0x225930 f (s.mem.read64 (Tables.off s 0xffffffffffffff88)) y t z) := by
  refine Push.single (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 29) 0xffffffffffffff88))
    (by change filterD.mem 0x22592c; decide) rfl rfl
    (by change instrAt (code quad) 0x22592c = _; cases quad <;> decide +kernel) (Machine.Perm.top_canRead _ 8) ?_
  change (if (!s.mem.canRead (Tables.off s 0xffffffffffffff88) 8) then _ else ((T s 0x22592c f x y t z).writeReg64 (.gpr 8) (s.mem.read64 (Tables.off s 0xffffffffffffff88))).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, put8]
  rfl

theorem step930 : Steps filterD (code quad) (T s 0x225930 f x y t z)
    (T s 0x225934 (cmp x 1) x y t z) := by
  refine Push.single (.addSubImm .W64 .SUBS .xzr (.gpr 8) 1 false)
    (by change filterD.mem 0x225930; decide) rfl rfl
    (by change instrAt (code quad) 0x225930 = _; cases quad <;> decide +kernel) trivial ?_
  rfl

theorem step934 : Steps filterD (code quad) (T s 0x225934 f x y t z)
    (T s (if ConditionHolds .NE f then 0x2259a0 else 0x225938) f x y t z) := by
  refine Push.single (.bCond .NE 0x6c)
    (by change filterD.mem 0x225934; decide) rfl rfl
    (by change instrAt (code quad) 0x225934 = _; cases quad <;> decide +kernel) trivial ?_
  change (if ConditionHolds .NE f then _ else _) = _
  split <;> rfl

theorem step9a0 : Steps filterD (code quad) (T s 0x2259a0 f x y t z)
    (T s 0x2259a4 (cmp (node s) (dst s)) x y t z) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 19) (.gpr 23) .LSL 0)
    (by change filterD.mem 0x2259a0; decide) rfl rfl
    (by change instrAt (code quad) 0x2259a0 = _; cases quad <;> decide +kernel) trivial ?_
  rfl

theorem step9a4 : Steps filterD (code quad) (T s 0x2259a4 f x y t z)
    (T s 0x2259a8 f x y (t+1) z) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 15) (.gpr 15) 1 false)
    (by change filterD.mem 0x2259a4; decide) rfl rfl
    (by change instrAt (code quad) 0x2259a4 = _; cases quad <;> decide +kernel) trivial ?_
  change ((T s 0x2259a4 f x y t z).writeReg64 (.gpr 15) (AddWithCarry64 t 1 false).1).advancePC = _
  simp only [plus, put15]
  rfl

theorem step9ac : Steps filterD (code quad) (T s 0x2259ac f x y t z)
    (T s 0x2259b0 f ((node s)+4) y t z) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 4 false)
    (by change filterD.mem 0x2259ac; decide) rfl rfl
    (by change instrAt (code quad) 0x2259ac = _; cases quad <;> decide +kernel) trivial ?_
  change ((T s 0x2259ac f x y t z).writeReg64 (.gpr 8) (AddWithCarry64 (node s) 4 false).1).advancePC = _
  simp only [plus, put8]
  rfl

theorem step9b8 : Steps filterD (code quad) (T s 0x2259b8 f x y t z)
    (T s 0x2259bc f x ((node s)+5) t z) := by
  refine Push.single (.addSubImm .W64 .ADD (.gpr 9) (.gpr 19) 5 false)
    (by change filterD.mem 0x2259b8; decide) rfl rfl
    (by change instrAt (code quad) 0x2259b8 = _; cases quad <;> decide +kernel) trivial ?_
  change ((T s 0x2259b8 f x y t z).writeReg64 (.gpr 9) (AddWithCarry64 (node s) 5 false).1).advancePC = _
  simp only [plus, put9]
  rfl

theorem step9a8 : Steps filterD (code quad) (T s 0x2259a8 f x y t z)
    (T s (if ConditionHolds .EQ f then 0x225a84 else 0x2259ac) f x y t z) := by
  refine Push.single (.bCond .EQ 0xdc)
    (by change filterD.mem 0x2259a8; decide) rfl rfl
    (by change instrAt (code quad) 0x2259a8 = _; cases quad <;> decide +kernel) trivial ?_
  change (if ConditionHolds .EQ f then _ else _) = _
  split <;> rfl

theorem step9b0 : Steps filterD (code quad) (T s 0x2259b0 f x y t z)
    (T s 0x2259b4 (cmp x (CSR.limit s)) x y t z) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 25) .LSL 0)
    (by change filterD.mem 0x2259b0; decide) rfl rfl
    (by change instrAt (code quad) 0x2259b0 = _; cases quad <;> decide +kernel) trivial ?_
  rfl

theorem step9b4 : Steps filterD (code quad) (T s 0x2259b4 f x y t z)
    (T s (if ConditionHolds .HI f then 0x225fd8 else 0x2259b8) f x y t z) := by
  refine Push.single (.bCond .HI 0x624)
    (by change filterD.mem 0x2259b4; decide) rfl rfl
    (by change instrAt (code quad) 0x2259b4 = _; cases quad <;> decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split <;> rfl

theorem step9bc : Steps filterD (code quad) (T s 0x2259bc f x y t z)
    (T s 0x2259c0 (cmp y (CSR.limit s)) x y t z) := by
  refine Push.single (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 25) .LSL 0)
    (by change filterD.mem 0x2259bc; decide) rfl rfl
    (by change instrAt (code quad) 0x2259bc = _; cases quad <;> decide +kernel) trivial ?_
  rfl

theorem step9c0 : Steps filterD (code quad) (T s 0x2259c0 f x y t z)
    (T s (if ConditionHolds .HI f then 0x225fc8 else 0x2259c4) f x y t z) := by
  refine Push.single (.bCond .HI 0x608)
    (by change filterD.mem 0x2259c0; decide) rfl rfl
    (by change instrAt (code quad) 0x2259c0 = _; cases quad <;> decide +kernel) trivial ?_
  change (if ConditionHolds .HI f then _ else _) = _
  split <;> rfl

end London.Search
