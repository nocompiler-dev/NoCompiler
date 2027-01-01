import Boundary
import NoCompiler.ISA.AArch64.Rel.Scratch
namespace London
open NoCompiler NoCompiler.ISA.AArch64 Arm64 Pop
set_option maxHeartbeats 3000000

namespace Pop

def slots (N : Nat) : List Rel.ScratchRange :=
  [⟨fun s => (base s).toNat + 8, fun _ => 8*(N+1)⟩]

theorem covers {s : State} {N k : Nat} {b : W}
    (bound : (base s).toNat + 8 + 8*(N+1) ≤ 2^64)
    (lo : 1 ≤ k) (hi : k ≤ N+1) (hb : b < 8) :
    Rel.ScratchRange.contains (slots N) s (addr s (w k) + b) := by
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change (base s).toNat + 8 ≤ _ ∧ _ < (base s).toNat + 8 + 8*(N+1)
  change b.toNat < 8 at hb
  simp [addr,w,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

-- x8 is the returned key. Include the other untouched caller registers.
def obs : Rel.Obs := ⟨[5,6,7,8,15,16,17,18,30],0⟩

-- The two heaps can already differ at entry. The caller retains the
-- representation invariant needed for the next iteration.
theorem paired {l r u v : State} {N : Nat} (hl : Entry l N) (hr : Entry r N)
    (regs : l.regs = r.regs) (sp : l.sp = r.sp)
    (bound : (base l).toNat + 8 + 8*(N+1) ≤ 2^64)
    (outside : ∀ x, ¬ Rel.ScratchRange.contains (slots N) l x → l.mem.read8 x = r.mem.read8 x)
    (rel : Quad.Same (N+1) (model l) (model r))
    (left : Rel.Run orig D l u) (right : Rel.Run opt D r v) :
    obs.EqScratch (slots N) l u v ∧ Quad.Same N (model u) (model v) := by
  have a := pop_equiv hl hr rel left right
  have sizeEq : n u = n v :=
    BitVec.eq_of_toNat_eq (a.left.remaining.trans a.right.remaining.symm)
  have keep (i : BitVec 5) (h : 4 < i) (j : i < 8 ∨ 14 < i)
      (p : i ≠ 19) (q : i ≠ 21) : u.regs.read i = v.regs.read i := by
    rw [a.left.untouched i h j p q,a.right.untouched i h j p q,regs]
  refine ⟨⟨a.left.pc.trans a.right.pc.symm,a.left.running.trans a.right.running.symm,
    ?_,?_⟩,a.heaps⟩
  · intro i hi
    simp only [obs,preservedRegs,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keep 5 (by decide) (by decide) (by decide) (by decide)
    · exact keep 6 (by decide) (by decide) (by decide) (by decide)
    · exact keep 7 (by decide) (by decide) (by decide) (by decide)
    · exact a.key
    · exact keep 15 (by decide) (by decide) (by decide) (by decide)
    · exact keep 16 (by decide) (by decide) (by decide) (by decide)
    · exact keep 17 (by decide) (by decide) (by decide) (by decide)
    · exact keep 18 (by decide) (by decide) (by decide) (by decide)
    · exact keep 30 (by decide) (by decide) (by decide) (by decide)
    · exact a.node
    · exact keep 20 (by decide) (by decide) (by decide) (by decide)
    · exact sizeEq
    · exact keep 22 (by decide) (by decide) (by decide) (by decide)
    · exact keep 23 (by decide) (by decide) (by decide) (by decide)
    · exact keep 24 (by decide) (by decide) (by decide) (by decide)
    · exact keep 25 (by decide) (by decide) (by decide) (by decide)
    · exact keep 26 (by decide) (by decide) (by decide) (by decide)
    · exact keep 27 (by decide) (by decide) (by decide) (by decide)
    · exact keep 28 (by decide) (by decide) (by decide) (by decide)
    · exact keep 29 (by decide) (by decide) (by decide) (by decide)
    · exact a.left.sp.trans (sp.trans a.right.sp.symm)
  · intro x _ hx
    have no : ∀ k, 1 ≤ k → k ≤ N+1 → ∀ b : W, b < 8 → x ≠ addr l (w k) + b :=
      fun k lo hi b hb e => hx (e.symm ▸ covers bound lo hi hb)
    have nr := no
    unfold addr base at nr
    rw [regs] at nr
    exact (a.left.frame x no).trans ((outside x hx).trans (a.right.frame x nr).symm)

def admissible (N : Nat) (io : Rel.Footprint) (s : State) :=
  Entry s N ∧ Quad.Same (N+1) (model s) (model s) ∧
  (base s).toNat + 8 + 8*(N+1) ≤ 2^64 ∧
  ∀ x, io s x → x.toNat < (base s).toNat + 8 ∨
    (base s).toNat + 8 + 8*(N+1) ≤ x.toNat

theorem pop_scratch (N : Nat) (io : Rel.Footprint) :
    Rel.PartialEquivWithScratch orig D 0x22587c opt D 0x22587c
      (admissible N io) obs io (slots N) := by
  constructor
  · intro s _ _ h
    constructor
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact h.2.2.1
    · rintro x hx ⟨a,ha,lo,hi⟩
      obtain rfl := List.mem_singleton.mp ha
      exact (h.2.2.2 x hx).elim (fun e => Nat.not_lt_of_ge lo e) (fun e => Nat.not_lt_of_ge e hi)
  intro s u v ⟨pc,_,h,rel,bound,_⟩ left right
  change Rel.Run opt D (s.setPC 0x22587c) v at right
  rw [← pc] at right
  exact (paired h h rfl rfl bound (fun _ _ => rfl) rel left right).1
end Pop

#print axioms Rel.scratch_empty_iff
#print axioms Rel.Obs.EqScratch.protectedByte
#print axioms Rel.PartialEquivWithScratch.continueWith
#print axioms Pop.paired
#print axioms Pop.pop_scratch
end London

namespace London.Tables
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 250000

def cell (p : State → W) : Rel.ScratchRange :=
  ⟨fun s => (p s).toNat + (src s).toNat * 8, fun _ => 8⟩

def cells := [cell n, cell prev]

theorem unchanged {s : State} {x : W} {io : Rel.Footprint}
    (valid : Rel.ScratchRange.Valid cells io s)
    (hx : ¬ Rel.ScratchRange.contains cells s x)
    (p : State → W) (hp : cell p ∈ cells) (m : Memory) (z : W) :
    (m.write64 (atSrc s (p s)) z).read8 x = m.read8 x := by
  apply Adequacy.read8_writeSized m .X64
  intro j hj eq
  change j < 8 at hj
  have bound := valid.1 _ hp
  apply hx
  refine ⟨cell p,hp,?_⟩
  rw [eq]
  simp [cell,atSrc,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq] at bound ⊢
  omega

theorem init_scratch (io : Rel.Footprint) :
    Rel.PartialEquivWithScratch rust DT 0x225850 packed DT 0x225850
      (fun s => Init s s ∧ Rel.ScratchRange.Valid cells io s)
      ⟨[8,10,15],0⟩ io cells := by
  refine ⟨fun _ _ _ h => h.2,?_⟩
  intro s u v ⟨pc,e,h,valid⟩ hl hr
  obtain ⟨a,b⟩ := common pc e.live
  change Rel.Run packed DT (s.setPC 0x225850) v at hr
  rw [b] at hr
  obtain ⟨rfl,rfl⟩ := (init_total h).runs (by rw [a]; exact hl) (by rw [a]; exact hr)
  refine ⟨rfl,rfl,?_,?_⟩
  · intro i hi
    simp only [preservedRegs,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [NoCompiler.ISA.AArch64.reg,initB,initQ,R,RegFile.read]
  · intro x _ hx
    have step := unchanged valid hx n (List.Mem.head _) s.mem
    exact ((unchanged valid hx prev (List.Mem.tail _ (List.Mem.head _)) (s.mem.write64 (atSrc s (n s)) 0) (src s)).trans (step 0)).trans
      (step (src s <<< 32)).symm

#print axioms init_scratch
end London.Tables
