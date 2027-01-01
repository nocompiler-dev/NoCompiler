import CSRWhole
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {l r a b : State} {work : List Rel.ScratchRange} {io : Rel.Footprint}
  {d : Layout} {i : W}

structure Start (s : State) (i : W) : Prop where
  pc : s.pc = 0x2259c4
  running : s.status = .Running
  first : s.regs.read 8 = i
  last : s.regs.read 9 = i+1

theorem Start.normal (h : Start l i) :
    E l 0x2259c4 l.pstate (l.regs.read 0) i (i+1) (l.regs.read 10)
      (l.regs.read 11) (l.regs.read 13) = l := by
  have e := normalize l h.running
  rw [h.pc,h.first,h.last] at e
  exact e

structure Conditions (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (d : Layout) (i : W) (l r : State) : Prop where
  startL : Start l i
  startR : Start r i
  safe : SafeRow l work io d l r
  initial : Inv l work (size l) l r
  records : Records d l.mem r.mem
  rowL : Row l i
  rowR : Row r i
  ptr : r.mem.canRead (frameSlot r) 8 = true
  first : PublicWord l io (loc l i)
  last : PublicWord l io (loc l (i+1))
  edge : startAt l i < startAt l (i+1) → PublicWord l io (loc l (offset l (startAt l i)))

-- Unlike the common-entry corollary, this statement allows different
-- representations of the live heaps and distance tables at row entry.
theorem whole_row (h : Conditions work io d i l r)
    (left : Rel.Run rust wholeB l a) (right : Rel.Run packed wholeQ r b) :
    EndRow l work io d (size a) a b ∧ Back a b ∧ a.regs.read 29 = l.regs.read 29 := by
  obtain ⟨u,lu,pu,tu⟩ := split_run loadSliceB (.refl _) left
  obtain ⟨v,lv,pv,tv⟩ := split_run loadSliceQ (.refl _) right
  have lo := public_read h.safe.valid h.initial h.first
  have hi := public_read h.safe.valid h.initial h.last
  obtain ⟨el,er⟩ := row_total (z:=l.regs.read 0) (a:=l.regs.read 10)
    (b:=l.regs.read 11) (d:=l.regs.read 13) (f:=l.pstate) (g:=r.pstate)
    (z':=r.regs.read 0) (a':=r.regs.read 10) (b':=r.regs.read 11)
    (d':=r.regs.read 13) h.rowL h.rowR h.ptr
  rw [h.startL.normal] at el
  rw [h.startR.normal] at er
  have eu := Core.Exec.run_all (fun _ _ _ _ st => st) el u lu
  have ev := Core.Exec.run_all (fun _ _ _ _ st => st) er v lv
  have rl := lu
  have rr := lv
  rw [← h.startL.normal] at rl
  rw [← h.startR.normal] at rr
  have finish : (if startAt l i < startAt l (i+1) then
      Rows d l work io (startAt l (i+1)) (size a) a b (startAt l i) (size l) u v
      else size a = size l ∧ a = u ∧ b = v) ∧ Back a b ∧ a.regs.read 29 = l.regs.read 29 := by
    subst u v
    simp only [rowB,rowQ,← lo,← hi] at pu pv tu tv ⊢
    by_cases more : startAt l i < startAt l (i+1)
    · simp only [more,↓reduceIte] at pu pv tu tv ⊢
      have len : nodes l = nodes r := h.initial.1.2 27 (by decide)
      have eq : word l (startAt l i) = word r (startAt l i) := by
        change startAt l (offset l (startAt l i)) = startAt r (offset r (startAt l i))
        unfold offset
        rw [← len]
        exact public_read h.safe.valid h.initial (h.edge more)
      exact decompose h.safe pu pv tu tv more (cursor eq) rfl
        ⟨savedE.chain (h.initial.1.chain savedE.flip),h.initial.2⟩ h.records
    · simp only [more,↓reduceIte] at tu tv ⊢
      have ea := stop_run (d:=wholeB)
        (a:=E l 0x225870 (cmp (startAt l i) (startAt l (i+1))) (l.regs.read 0)
          (startAt l i) (startAt l (i+1)) (l.regs.read 10) (l.regs.read 11) (l.regs.read 13))
        (fun hd => (by decide : ¬ wholeB.mem 0x225870) hd.1) tu
      have eb := stop_run (d:=wholeQ)
        (a:=E r 0x225870 (cmp (startAt l i) (startAt l (i+1))) (nodes r+5)
          (startAt l i) (startAt l (i+1)) (loc r i) (r.regs.read 11) (r.mem.read64 (frameSlot r)))
        (fun hd => (by decide : ¬ wholeQ.mem 0x225870) hd.1) tv
      exact ⟨⟨by rw [ea]; rfl,ea,eb⟩,by rw [ea,eb]; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩⟩
  exact ⟨row_scratch h.safe.valid h.initial h.records h.rowL h.rowR h.ptr
    h.first h.last h.edge rl rr finish.1,finish.2⟩

theorem common_row (work : List Rel.ScratchRange) (io : Rel.Footprint) :
    Rel.PartialEquivWithScratch rust wholeB 0x2259c4 packed wholeQ 0x2259c4
      (fun s => ∃ d i, Conditions work io d i s s) exitObs io work := by
  constructor
  · rintro s _ _ ⟨d,i,h⟩
    exact h.safe.valid
  rintro s a b ⟨pc,_,d,i,h⟩ left right
  change Rel.Run packed wholeQ (s.setPC 0x2259c4) b at right
  rw [← pc] at right
  exact (whole_row h left right).1.2.1

#print axioms whole_row
#print axioms common_row
end London.CSR
