import TableSteps
namespace London.Tables
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev reg (s : State) (i : BitVec 5) := s.regs.read i
abbrev start (s : State) (pc : W) :=
  R s pc s.pstate s.mem (reg s 8) (reg s 9) (reg s 10) (reg s 12)
    (reg s 15) (reg s 23) (reg s 25) (reg s 27)
abbrev prev (s : State) := s.mem.read64 (off s 0xffffffffffffff98)
abbrev costs (s : State) := s.mem.read64 (off s 0xffffffffffffffa0)
abbrev events (s : State) := s.mem.read64 (off s 0xffffffffffffff78)
abbrev low32 (m : Memory) (x : W) := Pop.w32 ((m.read32 x).zeroExtend 64)

-- Paired, exact poststates. The code domains contain disjoint straight-line
-- blocks. Each block stops at its own continuation.
def Pair (l r : State) (pc : W) (a b : State) :=
  Exec rust NoCompiler.Perm.top DT (· = a) (start l pc) ∧
  Exec packed NoCompiler.Perm.top DT (· = b) (start r pc)

variable {l r a b u v : State} {pc : W}

theorem Pair.runs (h : Pair l r pc a b)
    (hl : Rel.Run rust DT (start l pc) u) (hr : Rel.Run packed DT (start r pc) v) :
    u = a ∧ v = b :=
  ⟨Core.Exec.run_all (fun _ _ _ _ st => st) h.1 u hl,
   Core.Exec.run_all (fun _ _ _ _ st => st) h.2 v hr⟩

structure Init (l r : State) : Prop where
  stack : l.mem.canRead (off l 0xffffffffffffff98) 8 = true
  wc : l.mem.canWrite (atSrc l (n l)) 8 = true
  wp : l.mem.canWrite (atSrc l (prev l)) 8 = true
  wq : r.mem.canWrite (atSrc r (n r)) 8 = true
  separate : Relax.Apart (atSrc l (n l)) (atSrc l (prev l))
  source : src l = src r
  pair : reg l 8 = reg r 8

def initB (s : State) :=
  R s 0x225868 s.pstate
    ((s.mem.write64 (atSrc s (n s)) 0).write64 (atSrc s (prev s)) (src s))
    (reg s 8) (prev s) 1 (reg s 12) 0 (Pop.w32 (reg s 8)) (reg s 25) (reg s 27)
def initQ (s : State) :=
  R s 0x225868 s.pstate (s.mem.write64 (atSrc s (n s)) (src s <<< 32))
    (reg s 8) (src s <<< 32) 1 (reg s 12) 0 (Pop.w32 (reg s 8)) (reg s 25) (reg s 27)

theorem init_total (h : Init l r) : Pair l r 0x225850 (initB l) (initQ r) := by
  have out : ¬ DT.mem 0x225868 := by decide
  constructor
  · apply (B850 h.stack).trans (B854.trans (B858.trans B85c)) _
    apply (B860 h.wc).trans (B864 (canWrite_write64 h.wp)) _
    exact .done ⟨fun p => out p.1,rfl⟩
  · apply Q850.trans (Q854.trans (Q858.trans Q85c)) _
    apply (Q860 h.wq).trans Q864 _
    exact .done ⟨fun p => out p.1,rfl⟩

theorem init_equiv (h : Init l r) (hl : Rel.Run rust DT (start l 0x225850) u)
    (hr : Rel.Run packed DT (start r 0x225850) v) :
    u.pc = 0x225868 ∧ v.pc = 0x225868 ∧ reg u 23 = reg v 23 ∧
    reg u 15 = 0 ∧ reg v 15 = 0 ∧ reg u 10 = 1 ∧ reg v 10 = 1 ∧
    u.mem.read64 (atSrc l (n l)) = 0 ∧ u.mem.read64 (atSrc l (prev l)) = src l ∧
    v.mem.read64 (atSrc r (n r)) = Quad.pack 0 (Quad.low (src l)) := by
  obtain ⟨rfl,rfl⟩ := (init_total h).runs hl hr
  refine ⟨rfl,rfl,congrArg Pop.w32 h.pair,rfl,rfl,rfl,rfl,?_,same _ _ _,?_⟩
  · exact (Relax.preserved _ _ _ _ h.separate).trans (same _ _ _)
  · rw [h.source]
    change (r.mem.write64 _ _).read64 _ = _
    rw [same]
    simp [Quad.pack,Quad.low,BitVec.zeroExtend,BitVec.truncate]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; omega

theorem ne_test (x y : W) : (ConditionHolds .NE (cmp x y) = true) = (x ≠ y) := by
  change ((!ConditionHolds .EQ (cmp x y)) = true) = _
  unfold Ne
  rw [← CSR.equal]
  cases ConditionHolds .EQ (cmp x y) <;> decide

def stale (s : State) (x y : W) :=
  R s (if x ≠ y then 0x225870 else 0x22592c) (cmp x y) s.mem
    (reg s 8) (reg s 9) (reg s 10) (reg s 12) (reg s 15) (reg s 23) (reg s 25) (reg s 27)

theorem stale_total (l r : State) : Pair l r 0x225924
    (stale l (reg l 8) (du l)) (stale r (du r) (Pop.w32 (reg r 8))) := by
  have skip : ¬ DT.mem 0x225870 := by decide
  have live : ¬ DT.mem 0x22592c := by decide
  constructor
  · apply B924.trans B928 _
    simp only [stale,ne_test,reg]
    split
    · exact .done ⟨fun p => skip p.1,rfl⟩
    · exact .done ⟨fun p => live p.1,rfl⟩
  · apply Q924.trans Q928 _
    simp only [stale,ne_test,reg]
    split
    · exact .done ⟨fun p => skip p.1,rfl⟩
    · exact .done ⟨fun p => live p.1,rfl⟩

theorem stale_equiv (cost : reg l 8 = Pop.w32 (reg r 8)) (key : du l = du r)
    (hl : Rel.Run rust DT (start l 0x225924) u) (hr : Rel.Run packed DT (start r 0x225924) v) :
    u.pc = v.pc ∧ u.mem = l.mem ∧ v.mem = r.mem := by
  obtain ⟨rfl,rfl⟩ := (stale_total l r).runs hl hr
  refine ⟨?_,rfl,rfl⟩
  change (if reg l 8 ≠ du l then (0x225870 : W) else 0x22592c) =
    (if du r ≠ Pop.w32 (reg r 8) then 0x225870 else 0x22592c)
  rw [cost,key]
  simp only [ne_eq,eq_comm]

def event (s : State) (x : W) :=
  R s 0x225960 s.pstate s.mem x (events s) (reg s 10) (reg s 12)
    (reg s 15) (reg s 23) (reg s 15) (reg s 25)
abbrev parentWord (s : State) := s.mem.read64 (atNode s (prev s))
abbrev recordWord (s : State) := s.mem.read64 (atNode s (costs s))

structure Trace (l r : State) : Prop where
  p : l.mem.canRead (off l 0xffffffffffffff98) 8 = true
  c : r.mem.canRead (off r 0xffffffffffffffa0) 8 = true
  eventsL : l.mem.canRead (off l 0xffffffffffffff78) 8 = true
  eventsR : r.mem.canRead (off r 0xffffffffffffff78) 8 = true
  lp : l.mem.canRead (atNode l (prev l)) 8 = true
  rp : r.mem.canRead (atNode r (costs r)) 8 = true

theorem event_total (h : Trace l r) : Pair l r 0x225948
    (event l (node l ||| (parentWord l <<< 32))) (event r (masked (recordWord r) (node r))) := by
  have out : ¬ DT.mem 0x225960 := by decide
  constructor
  · apply (B948 h.p).trans ((B94c h.eventsL).trans (B950.trans B954)) _
    apply (B958 h.lp).trans B95c _
    exact .done ⟨fun p => out p.1,rfl⟩
  · apply (Q948 h.c).trans ((Q94c h.eventsR).trans (Q950.trans Q954)) _
    apply (Q958 h.rp).trans Q95c _
    exact .done ⟨fun p => out p.1,rfl⟩

theorem mask_low (x : BitVec 32) :
    (x.zeroExtend 64 &&& 0xffffffff#64) = x.zeroExtend 64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [show 0xffffffff#64 = ~~~((~~~(0#64)) <<< 32) by decide]
  simp only [BitVec.getElem_and,BitVec.getElem_not,BitVec.getElem_shiftLeft]
  by_cases h : i < 32
  · simp [h]
  · simp [h,BitVec.zeroExtend,BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ i)]

theorem event_equiv (h : Trace l r) (id p cost : BitVec 32)
    (nl : node l = id.zeroExtend 64) (nr : node r = id.zeroExtend 64)
    (pl : parentWord l = p.zeroExtend 64) (pr : recordWord r = Quad.pack cost p)
    (hl : Rel.Run rust DT (start l 0x225948) u) (hr : Rel.Run packed DT (start r 0x225948) v) :
    reg u 8 = reg v 8 ∧ reg u 8 = Quad.pack id p := by
  obtain ⟨rfl,rfl⟩ := (event_total h).runs hl hr
  change node l ||| (parentWord l <<< 32) = masked (recordWord r) (node r) ∧
    node l ||| (parentWord l <<< 32) = Quad.pack id p
  rw [nl,nr,pl,pr,masked,BitVec.ushiftRight_zero,mask_low]
  exact ⟨(Quad.trace_word cost p id).symm,rfl⟩

-- Relate the machine's little-endian loads at offsets zero and four to
-- the low and high words of the full record used in the update proof.
theorem split64 (m : Memory) (x : W) :
    m.read64 x = (m.read32 (x+4) ++ m.read32 x) := by
  simp [Memory.read64, Memory.read32, BitVec.add_assoc]
  suffices ∀ a b c d e f g h : BitVec 8, (((((((a ++ b) ++ c) ++ d) ++ e) ++ f) ++ g) ++ h) =
      (((a ++ b) ++ c) ++ d) ++ (((e ++ f) ++ g) ++ h) from this _ _ _ _ _ _ _ _
  intro a b c d e f g h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append]
  repeat
    first | rfl | omega | split

theorem read_parts (m : Memory) (x : W) :
    low32 m x = (Quad.low (m.read64 x)).zeroExtend 64 ∧
    low32 m (x+4) = (Quad.high (m.read64 x)).zeroExtend 64 := by
  rw [split64]
  have high (a b : BitVec 32) : Quad.high (a ++ b) = a := by
    have e : Quad.high (a ++ b) = (a ++ b).extractLsb' 32 32 := by
      apply BitVec.eq_of_toNat_eq
      simp [Quad.high,BitVec.truncate,BitVec.extractLsb']
    rw [e,BitVec.extractLsb'_append_eq_left]
  rw [high]
  simp [low32,Pop.w32,Quad.low,BitVec.truncate,BitVec.zeroExtend]
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  generalize m.read32 (x+4) = a, m.read32 x = b
  simp only [BitVec.getElem_setWidth]
  erw [BitVec.getLsbD_append, ite_eq_left hi,BitVec.getLsbD_eq_getElem hi]

-- Read the updated slot using the same access widths as output and reconstruction.
theorem readback (h : Relax.Entry l r) (better : Relax.improve l)
    (hl : Rel.Run Relax.rust Relax.DB l u) (hr : Rel.Run Relax.packed Relax.DQ r v) :
    u.mem.read64 (Relax.slot l (Relax.cost l)) =
      low32 v.mem (Relax.slot r (Relax.table r)) ∧
    u.mem.read64 (Relax.slot l (Relax.prev l)) =
      low32 v.mem (Relax.slot r (Relax.table r)+4) := by
  have eq := (Relax.relax_equiv h hl hr).2
  rw [ite_eq_left better] at eq
  obtain ⟨_,_,_,_,_,_,dist,par,lo,hi⟩ := eq
  obtain ⟨a,b⟩ := read_parts v.mem (Relax.slot r (Relax.table r))
  exact ⟨dist.trans (a.trans lo).symm,par.trans (b.trans hi).symm⟩

#print axioms readback

abbrev parentLoc (s : State) (p : W) := p + (reg s 23 <<< 3)
def pathResult (s : State) (c u : W) :=
  R s 0x225aec s.pstate s.mem (reg s 8) (reg s 9) (reg s 10) c
    (reg s 15) u (reg s 25) (reg s 27)
structure Reconstruct (l r : State) : Prop where
  stack : l.mem.canRead (off l 0xffffffffffffff98) 8 = true
  original : l.mem.canRead (parentLoc l (prev l)) 8 = true
  packed : r.mem.canRead (parentLoc r (n r)+4) 4 = true

theorem path_total (h : Reconstruct l r) :
    Pair l r 0x225ae4
      (pathResult l (prev l) (l.mem.read64 (parentLoc l (prev l))))
      (pathResult r (parentLoc r (n r)) (low32 r.mem (parentLoc r (n r)+4))) := by
  have out : ¬ DT.mem 0x225aec := by decide
  constructor
  · apply (Bae4 h.stack).trans (Bae8 h.original) _
    exact .done ⟨fun p => out p.1,rfl⟩
  · apply Qae4.trans (Qae8 h.packed) _
    exact .done ⟨fun p => out p.1,rfl⟩

theorem path_equiv (h : Reconstruct l r)
    (parent : l.mem.read64 (parentLoc l (prev l)) =
      (Quad.high (r.mem.read64 (parentLoc r (n r)))).zeroExtend 64)
    (hl : Rel.Run rust DT (start l 0x225ae4) u) (hr : Rel.Run packed DT (start r 0x225ae4) v) :
    reg u 23 = reg v 23 ∧ u.pc = 0x225aec ∧ v.pc = 0x225aec ∧ u.mem = l.mem ∧ v.mem = r.mem := by
  obtain ⟨rfl,rfl⟩ := (path_total h).runs hl hr
  exact ⟨parent.trans (read_parts _ _).2.symm,rfl,rfl,rfl,rfl⟩

def output (s : State) (pc value : W) :=
  R s (pc+4) s.pstate s.mem value (reg s 9) (reg s 10) (reg s 12)
    (reg s 15) (reg s 23) (reg s 25) (reg s 27)

theorem output_total (atPC : pc = 0x225a9c ∨ pc = 0x225b34)
    (rl : l.mem.canRead (ptr l+0) 8 = true) (rr : r.mem.canRead (ptr r+0) 4 = true) :
    Pair l r pc (output l pc (l.mem.read64 (ptr l+0))) (output r pc (low32 r.mem (ptr r+0))) := by
  rcases atPC with e | e <;> subst pc
  · have out : ¬ DT.mem 0x225aa0 := by decide
    exact ⟨Ba9c rl _ (.done ⟨fun p => out p.1,rfl⟩),Qa9c rr _ (.done ⟨fun p => out p.1,rfl⟩)⟩
  · have out : ¬ DT.mem 0x225b38 := by decide
    exact ⟨Bb34 rl _ (.done ⟨fun p => out p.1,rfl⟩),Qb34 rr _ (.done ⟨fun p => out p.1,rfl⟩)⟩

theorem output_equiv (atPC : pc = 0x225a9c ∨ pc = 0x225b34)
    (rl : l.mem.canRead (ptr l+0) 8 = true) (rr : r.mem.canRead (ptr r+0) 4 = true)
    (distance : l.mem.read64 (ptr l+0) = (Quad.low (r.mem.read64 (ptr r+0))).zeroExtend 64)
    (hl : Rel.Run rust DT (start l pc) u) (hr : Rel.Run packed DT (start r pc) v) :
    reg u 8 = reg v 8 ∧ u.pc = pc+4 ∧ v.pc = pc+4 ∧ u.mem = l.mem ∧ v.mem = r.mem := by
  obtain ⟨rfl,rfl⟩ := (output_total atPC rl rr).runs hl hr
  exact ⟨distance.trans (read_parts _ _).1.symm,rfl,rfl,rfl,rfl⟩

#print axioms init_total
#print axioms init_equiv
#print axioms stale_total
#print axioms stale_equiv
#print axioms event_total
#print axioms event_equiv
#print axioms path_total
#print axioms path_equiv
#print axioms output_total
#print axioms output_equiv
end London.Tables
