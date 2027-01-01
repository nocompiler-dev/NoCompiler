import PushLoop
namespace London.Push
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- x21 already contains N+1, x10 is the incoming packed key.
abbrev incoming (s : State) := s.regs.read 10
structure Ready (s : State) (N : Nat) (pc : W) : Prop where
  start : s.pc = pc
  live : s.status = .Running
  sz : size s = N+1
  buf : Buffer s s.mem (model s)

variable {l r s : State} {N : Nat}

theorem Ready.init {pc : W} (h : Ready s N pc) :
    X s pc s.pstate s.mem (s.regs.read 11) (s.regs.read 12) (s.regs.read 13) (s.regs.read 14) = s := by
  unfold X count
  rw [← normalize]
  unfold I
  rw [← h.start,← h.live]

theorem Ready.word {pc : W} (h : Ready s N pc) : n s = w (N+1) := by
  rw [← h.sz]
  simp [size,w]

abbrev resulting (s : State) (d : Quad.Layout) (N : Nat) :=
  Quad.rise d (model s) (N+1) (incoming s).toNat

theorem bin_total (h : Ready s N 0x225a30) (flags : s.pstate = cmp (n s) 2) :
    Bin s (resulting s Quad.binary N) s := by
  have start := h.init
  conv => rhs; rw [← start]
  unfold X
  apply (B30.trans B34) _
  rw [flags,h.word]
  have hi : N+1 ≤ size s := Nat.le_of_eq h.sz.symm
  have test : w (N+1) < 2 ↔ N = 0 := by
    have := h.buf.small
    rw [h.sz] at this
    simp [BitVec.lt_def,w]; omega
  by_cases empty : N = 0
  · subst N
    simp only [cc,test,decide_true,↓reduceIte]
    unfold resulting
    rw [Quad.rise]
    simp only [show ¬1 < 0+1 by decide, false_and,↓reduceDIte]
    exact finishBin h.buf (by decide) hi
  · simp only [cc,test,empty,decide_false,Bool.false_eq_true,↓reduceIte]
    apply B38 _
    rw [h.word]
    exact bin_loop h.buf (by omega) hi

theorem four_total (h : Ready s N 0x225a1c) : Four s (resulting s Quad.quad N) s := by
  have start := h.init
  conv => rhs; rw [← start]
  unfold X
  apply (Q1c.trans (Q20.trans Q24)) _
  rw [h.word]
  have hi : N+1 ≤ size s := Nat.le_of_eq h.sz.symm
  simp only [carry,h.buf.fit hi,not_true,↓reduceIte]
  apply (Q28.trans Q2c) _
  have test : w (N+1) ≤ 1 ↔ N = 0 := by
    have := h.buf.small
    rw [h.sz] at this
    simp [BitVec.le_def,w]; omega
  by_cases empty : N = 0
  · subst N
    simp only [ls,test,decide_true,↓reduceIte]
    unfold resulting
    rw [Quad.rise]
    simp only [show ¬1 < 0+1 by decide,false_and,↓reduceDIte]
    exact finishFour h.buf (by decide) hi
  · simp only [ls,test,empty,decide_false,Bool.false_eq_true,↓reduceIte]
    exact four_loop h.buf (by omega) hi

theorem push_total (hl : Ready l N 0x225a30) (hr : Ready r N 0x225a1c)
    (flags : l.pstate = cmp (n l) 2) :
    Exec left NoCompiler.Perm.top DB (Post l 0x225a80 (resulting l Quad.binary N)) l ∧
    Exec right NoCompiler.Perm.top DQ (Post r 0x225a58 (resulting r Quad.quad N)) r :=
  ⟨bin_total hl flags,four_total hr⟩

structure Effect (s y : State) (pc : W) : Prop where
  next : y.pc = pc
  live : y.status = .Running
  sameSize : n y = n s
  sp : y.sp = s.sp
  vec : y.vregs = s.vregs
  preserved : ∀ k : BitVec 5, k ≠ 11 → k ≠ 12 → k ≠ 13 → k ≠ 14 →
    y.regs.read k = s.regs.read k
  costBase : pc = 0x225a58 → y.regs.read 13 = s.regs.read 13
  other : pc = 0x225a80 → y.regs.read 14 = s.regs.read 14
  frame : ∀ x : W, (∀ k, 1 ≤ k → k ≤ size s → ∀ b : W, b < 8 →
    x ≠ addr s (w k) + b) → y.mem.read8 x = s.mem.read8 x

theorem effect {B : Quad.Mem} {y : State} {pc : W} (ex : Post s pc B y) :
    Effect s y pc ∧ ∀ k, k ≤ size s → B k = model y k := by
  obtain ⟨f,m,j,c,d,e,h,rfl,h13,h14⟩ := ex
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,?_,h13,h14,h.frame⟩,fun k hk => (h.read k hk).symm⟩
  intro k h11 h12 h13 h14
  simp only [X,S,count,RegFile.read,h11,h12,h13,h14,↓reduceIte]
  repeat' first | split | subst k | rfl

theorem push_equiv {l' r' : State} (hl : Ready l N 0x225a30) (hr : Ready r N 0x225a1c)
    (flags : l.pstate = cmp (n l) 2) (key : incoming l = incoming r)
    (rel : Quad.Same N (model l) (model r))
    (runL : Rel.Run left DB l l') (runR : Rel.Run right DQ r r') :
    Effect l l' 0x225a80 ∧ Effect r r' 0x225a58 ∧ Quad.Same (N+1) (model l') (model r') := by
  obtain ⟨el,er⟩ := push_total hl hr flags
  obtain ⟨la,ma⟩ := effect (Core.Exec.run_all (fun _ _ _ _ st => st) el l' runL)
  obtain ⟨rb,mb⟩ := effect (Core.Exec.run_all (fun _ _ _ _ st => st) er r' runR)
  rw [hl.sz] at ma
  rw [hr.sz] at mb
  have same : Quad.Same (N+1) (resulting l Quad.binary N) (resulting r Quad.quad N) := by
    unfold resulting
    rw [key]
    exact Quad.insert_same rel _
  have ta := transfer ma same.1
  have tb := transfer mb same.2.1
  exact ⟨la,rb,ta.1,tb.1,fun x => by rw [← ta.2,← tb.2,same.2.2]⟩

#print axioms push_total
#print axioms push_equiv
end London.Push
