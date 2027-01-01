import CSRLoop
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 1000000
variable {s l r u v a b : State} {work : List Rel.ScratchRange} {io : Rel.Footprint}
  {i : W} {N M : Nat} {d : Layout}

def PublicWord (s : State) (io : Rel.Footprint) (p : W) :=
  ∀ t : W, t < 8 → io s (p+t)

theorem public_read (valid : Rel.ScratchRange.Valid work io s) (inv : Inv s work N l r)
    (pub : PublicWord s io (loc l i)) : startAt l i = startAt r i := by
  have ptr : input l = input r := inv.1.2 20 (by decide)
  unfold startAt loc
  rw [← ptr]
  exact word_eq (fun t ht => inv.2.2 _ (valid.2 _ (pub t ht)))

def EndRow (s : State) (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (d : Layout) (M : Nat) (a b : State) :=
  Records d a.mem b.mem ∧ exitObs.EqScratch work s a b ∧
  Quad.Same M (model a) (model b) ∧ Saved a b ∧ ∀ z, io s z → a.mem.read8 z = b.mem.read8 z

-- Connect the real row prologue to the first relaxation. A zero-length
-- row exits in the prologue and needs no relaxation or edge-load evidence.
theorem row_scratch {z z' m m' k k' t t' : W} {f g : PState}
    (valid : Rel.ScratchRange.Valid work io s) (inv : Inv s work N l r)
    (old : Records d l.mem r.mem) (hl : Row l i) (hr : Row r i)
    (ptr : r.mem.canRead (frameSlot r) 8 = true)
    (first : PublicWord s io (loc l i)) (last : PublicWord s io (loc l (i+1)))
    (edge : startAt l i < startAt l (i+1) →
      PublicWord s io (loc l (offset l (startAt l i))))
    (rl : Rel.Run rust DB (E l 0x2259c4 f z i (i+1) m k t) u)
    (rr : Rel.Run packed DQ (E r 0x2259c4 g z' i (i+1) m' k' t') v)
    (tail : if startAt l i < startAt l (i+1) then
      Rows d s work io (startAt l (i+1)) M a b (startAt l i) N u v
      else M = N ∧ a = u ∧ b = v) :
    EndRow s work io d M a b := by
  have lo := public_read valid inv first
  have hi := public_read valid inv last
  obtain ⟨el,er⟩ := row_total (z:=z) (a:=m) (b:=k) (d:=t) (f:=f) (g:=g)
    (z':=z') (a':=m') (b':=k') (d':=t') hl hr ptr
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) el u rl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) er v rr
  subst u v
  simp only [rowB,rowQ,← lo,← hi] at tail
  by_cases more : startAt l i < startAt l (i+1)
  · simp only [more,↓reduceIte] at tail
    have len : nodes l = nodes r := inv.1.2 27 (by decide)
    have eq : word l (startAt l i) = word r (startAt l i) := by
      change startAt l (offset l (startAt l i)) = startAt r (offset r (startAt l i))
      unfold offset
      rw [← len]
      exact public_read valid inv (edge more)
    exact rows_equiv valid tail (cursor eq) rfl
      ⟨savedE.chain (inv.1.chain savedE.flip),inv.2⟩ old
  · simp only [more,↓reduceIte] at tail
    obtain ⟨rfl,rfl,rfl⟩ := tail
    refine ⟨old,⟨rfl,rfl,?_,fun x _ hx => inv.2.2 x hx⟩,inv.2.1,savedE.chain (inv.1.chain savedE.flip),
      fun x hx => inv.2.2 x (valid.2 x hx)⟩
    intro q hq
    simp only [exitObs,preservedRegs,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    all_goals first | exact inv.1.1 | apply inv.1.2; decide

#print axioms row_scratch
end London.CSR
