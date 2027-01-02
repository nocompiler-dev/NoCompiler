import RelaxSteps
namespace London.Relax
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev cost (s : State) := s.mem.read64 (costSlot s)
abbrev prev (s : State) := s.mem.read64 (prevSlot s)
abbrev table (s : State) := s.regs.read 13
abbrev originalCost (s : State) := s.mem.read64 (slot s (cost s))
abbrev previousWord (s : State) := s.mem.read64 (slot s (table s))
def Apart (x y : W) := ∀ a b : W, a < 8 → b < 8 → x+a ≠ y+b

theorem preserved (m : Memory) (x y v : W) (ne : Apart x y) :
    (m.write64 y v).read64 x = m.read64 x := by
  have byte (i : W) (hi : i < 8) :
      (m.write64 y v).read8 (x+i) = m.read8 (x+i) := by
    apply Adequacy.read8_writeSized m .X64
    intro j hj
    change j < 8 at hj
    exact ne i _ hi (by simp [BitVec.lt_def]; omega)
  unfold Memory.read64
  simp only [byte 0#64 (by decide),byte 1#64 (by decide),byte 2#64 (by decide),
    byte 3#64 (by decide),byte 4#64 (by decide),byte 5#64 (by decide),
    byte 6#64 (by decide),byte 7#64 (by decide)]

structure Entry (l r : State) : Prop where
  lpc : l.pc = 0x225a04
  rpc : r.pc = 0x2259fc
  llive : l.status = .Running
  rlive : r.status = .Running
  nodeEq : node l = node r
  parentEq : parent l = parent r
  parentFits : parent l = (Quad.low (parent l)).zeroExtend 64
  distEq : dist l = dist r
  edgeEq : count l = count r
  sizeEq : n l = n r
  costEq : originalCost l = Pop.w32 (previousWord r)
  cptr : l.mem.canRead (costSlot l) 8 = true
  pptr : l.mem.canRead (prevSlot l) 8 = true
  cr : l.mem.canRead (slot l (cost l)) 8 = true
  cw : l.mem.canWrite (slot l (cost l)) 8 = true
  pw : l.mem.canWrite (slot l (prev l)) 8 = true
  qr : r.mem.canRead (slot r (table r)) 8 = true
  qw : r.mem.canWrite (slot r (table r)) 8 = true
  separate : Apart (slot l (cost l)) (slot l (prev l))

def improve (l : State) := candidate l < originalCost l
instance (l : State) : Decidable (improve l) := inferInstanceAs (Decidable (candidate l < originalCost l))

def afterB (s : State) :=
  if improve s then
    R s 0x225a30 (cmp (n s+1) 2)
      ((s.mem.write64 (slot s (cost s)) (candidate s)).write64 (slot s (prev s)) (parent s))
      (newKey s) (prev s) (cost s) (n s+1)
  else R s 0x2259d8 (cmp (candidate s) (originalCost s)) s.mem
    (candidate s) (originalCost s) (cost s) (n s)

def afterQ (s : State) :=
  if candidate s < Pop.w32 (previousWord s) then
    R s 0x225a1c (cmp (candidate s) (Pop.w32 (previousWord s)))
      (s.mem.write64 (slot s (table s)) (update s)) (newKey s) (update s) (table s) (n s+1)
  else R s 0x225a58 (cmp (candidate s) (Pop.w32 (previousWord s))) s.mem
    (candidate s) (previousWord s) (table s) (n s)

variable {l r : State}

theorem init {s : State} {pc : W} (h : s.pc = pc) (live : s.status = .Running) :
    R s pc s.pstate s.mem (count s) (s.regs.read 12) (table s) (n s) = s := by
  have eq : (fun k : BitVec 5 => if k = 10 then count s else if k = 12 then s.regs.read 12 else
      if k = 13 then table s else if k = 21 then n s else s.regs.read k) = s.regs.regs := by
    funext k
    repeat' first | split | subst k | rfl
  unfold R
  rw [eq,← h,← live]

theorem bin_total (h : Entry l r) :
    Exec rust NoCompiler.Perm.top DB (· = afterB l) l := by
  conv => rhs; rw [← init h.lpc h.llive]
  apply (Ba04 h.cptr).trans (Ba08.trans ((Ba0c h.cr).trans (Ba10.trans Ba14))) _
  change Exec _ _ _ _ (R l (if ConditionHolds .CS (cmp (candidate l) (originalCost l))
    then 0x2259d8 else 0x225a18) _ _ _ _ _ _)
  by_cases better : candidate l < originalCost l
  · simp only [carry,better,not_true,↓reduceIte]
    apply (Ba18 h.pptr).trans (Ba1c.trans ((Ba20 h.cw).trans (Ba24.trans Ba28))) _
    apply Ba2c (canWrite_write64 h.pw) _
    have out : ¬ DB.mem 0x225a30 := by decide
    refine .done ⟨fun here => out here.1,?_⟩
    rw [afterB,ite_eq_left (show improve l from better)]
  · simp only [carry,better,not_false_eq_true,↓reduceIte]
    have out : ¬ DB.mem 0x2259d8 := by decide
    refine .done ⟨fun here => out here.1,?_⟩
    rw [afterB,ite_eq_right (show ¬improve l from better)]

theorem four_total (h : Entry l r) :
    Exec packed NoCompiler.Perm.top DQ (· = afterQ r) r := by
  conv => rhs; rw [← init h.rpc h.rlive]
  apply (Q9fc h.qr).trans (Qa00.trans (Qa04.trans Qa08)) _
  change Exec _ _ _ _ (R r (if ConditionHolds .CS (cmp (candidate r) (Pop.w32 (previousWord r)))
    then 0x225a58 else 0x225a0c) _ _ _ _ _ _)
  by_cases better : candidate r < Pop.w32 (previousWord r)
  · simp only [carry,better,not_true,↓reduceIte]
    apply Qa0c.trans (Qa10.trans ((Qa14 h.qw).trans Qa18)) _
    have out : ¬ DQ.mem 0x225a1c := by decide
    refine .done ⟨fun here => out here.1,?_⟩
    rw [afterQ,ite_eq_left better]
  · simp only [carry,better,not_false_eq_true,↓reduceIte]
    have out : ¬ DQ.mem 0x225a58 := by decide
    refine .done ⟨fun here => out here.1,?_⟩
    rw [afterQ,ite_eq_right better]

theorem relax_total (h : Entry l r) :
    Exec rust NoCompiler.Perm.top DB (· = afterB l) l ∧
    Exec packed NoCompiler.Perm.top DQ (· = afterQ r) r := ⟨bin_total h,four_total h⟩

def Agree (l r x y : State) :=
  n x = n y ∧
  if improve l then
    x.pc = 0x225a30 ∧ y.pc = 0x225a1c ∧ x.pstate = cmp (n x) 2 ∧
    incoming x = newKey l ∧ incoming x = incoming y ∧ n x = n l+1 ∧
    x.mem.read64 (slot l (cost l)) = candidate l ∧
    x.mem.read64 (slot l (prev l)) = parent l ∧
    Pop.w32 (y.mem.read64 (slot r (table r))) = candidate l ∧
    (Quad.high (y.mem.read64 (slot r (table r)))).zeroExtend 64 = parent l
  else x.pc = 0x2259d8 ∧ y.pc = 0x225a58 ∧ n x = n l ∧ x.mem = l.mem ∧ y.mem = r.mem

theorem relax_equiv {x y : State} (h : Entry l r)
    (hl : Rel.Run rust DB l x) (hr : Rel.Run packed DQ r y) : Agree l r x y := by
  have el := Core.Exec.run_all (fun _ _ _ _ st => st) (bin_total h) x hl
  have er := Core.Exec.run_all (fun _ _ _ _ st => st) (four_total h) y hr
  subst x y
  have eq : candidate l = candidate r := by unfold candidate; rw [h.distEq,h.edgeEq]
  have branch : (candidate r < Pop.w32 (previousWord r)) = improve l := by
    unfold improve; rw [eq,h.costEq]
  unfold Agree afterB afterQ
  simp only [branch]
  by_cases lt : improve l
  · simp only [lt,↓reduceIte]
    refine ⟨congrArg (· + 1) h.sizeEq,rfl,rfl,rfl,rfl,?_,rfl,?_,?_,?_,?_⟩
    · change newKey l = newKey r
      unfold newKey; rw [h.nodeEq,eq]
    · exact (preserved _ _ _ _ h.separate).trans (same _ _ _)
    · exact same _ _ _
    all_goals
      have fits : candidate l < (Quad.low (previousWord r)).zeroExtend 64 := by
        unfold improve at lt; rw [h.costEq] at lt; exact lt
      have sm := Quad.improve _ _ (Quad.low (parent l)) fits
      have pack : update r = Quad.pack (Quad.low (candidate l)) (Quad.low (parent l)) := by
        unfold update; rw [← eq,← h.parentEq]
        exact (congrArg (fun v : W => candidate l ||| (v <<< 32)) h.parentFits).trans sm.1
      have stored : (r.mem.write64 (slot r (table r)) (update r)).read64 (slot r (table r)) =
          Quad.pack (Quad.low (candidate l)) (Quad.low (parent l)) := (same _ _ _).trans pack
    · exact (congrArg (fun v => (Quad.low v).zeroExtend 64) stored).trans
        ((congrArg (fun x => x.1.zeroExtend 64) (Quad.unpack _ _)).trans sm.2)
    · exact (congrArg (fun v => (Quad.high v).zeroExtend 64) stored).trans
        ((congrArg (fun x => x.2.zeroExtend 64) (Quad.unpack _ _)).trans h.parentFits.symm)
  · simp only [lt,↓reduceIte]
    exact ⟨h.sizeEq,rfl,rfl,rfl,rfl,rfl⟩

#print axioms relax_total
#print axioms relax_equiv
end London.Relax
