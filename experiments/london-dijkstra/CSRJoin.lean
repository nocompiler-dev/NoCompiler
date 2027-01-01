import RelaxScratch
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 800000
variable {l r x y u v a b : State} {i j : W} {N : Nat} {io : Rel.Footprint}

def AtCursor (u v : State) (i j : W) :=
  (u.pc = 0x225a80 ∨ u.pc = 0x2259d8) ∧ v.pc = 0x225a58 ∧
  u.status = .Running ∧ v.status = .Running ∧
  u.regs.read 8 = i ∧ v.regs.read 8 = i+1 ∧ u.regs.read 9 = j ∧ v.regs.read 9 = j

theorem normalize (s : State) (live : s.status = .Running) :
    E s s.pc s.pstate (s.regs.read 0) (s.regs.read 8) (s.regs.read 9)
      (s.regs.read 10) (s.regs.read 11) (s.regs.read 13) = s := by
  have eq : (fun k : BitVec 5 => if k = 0 then s.regs.read 0 else if k = 8 then s.regs.read 8 else
      if k = 9 then s.regs.read 9 else if k = 10 then s.regs.read 10 else
      if k = 11 then s.regs.read 11 else if k = 13 then s.regs.read 13 else s.regs.read k) =
      s.regs.regs := by
    funext k
    repeat' first | split | subst k | rfl
  unfold E
  rw [eq,← live]

def Saved (s t : State) :=
  s.sp = t.sp ∧ ∀ k : BitVec 5, 15 ≤ k → s.regs.read k = t.regs.read k

theorem savedE {s : State} {pc z m d p q t : W} {f : PState} :
    Saved (E s pc f z m d p q t) s := by
  refine ⟨rfl,?_⟩
  intro k hk
  have ne (i : BitVec 5) (lt : i < 15) : k ≠ i := by bv_omega
  simp only [E,RegFile.read,ne 0 (by decide),ne 8 (by decide),ne 9 (by decide),
    ne 10 (by decide),ne 11 (by decide),ne 13 (by decide),↓reduceIte]

def Next (i j : W) (u v a b : State) :=
  a.mem = u.mem ∧ b.mem = v.mem ∧ n a = n u ∧ n b = n v ∧
  model a = model u ∧ model b = model v ∧
  a.regs.read 8 = i+1 ∧ b.regs.read 8 = i+1 ∧
  Saved a u ∧ Saved b v ∧ a.status = .Running ∧ b.status = .Running ∧
  a.regs.read 9 = j ∧ b.regs.read 9 = j ∧ b.regs.read 0 = v.regs.read 0 ∧
  if i+1 = j then a.pc = 0x225870 ∧ b.pc = 0x225870
  else a.pc = 0x2259e4 ∧ b.pc = 0x2259dc

theorem join (c : AtCursor u v i j) (more : i < j) :
    (∃ a, Rel.Run rust nextB u a) ∧ (∃ b, Rel.Run packed nextQ v b) ∧
    ∀ a b, Rel.Run rust nextB u a → Rel.Run packed nextQ v b → Next i j u v a b := by
  obtain ⟨path,pc,lu,lv,ui,vi,uj,vj⟩ := c
  have eu := normalize u lu
  have ev := normalize v lv
  rw [ui,uj] at eu
  rw [pc,vi,vj] at ev
  obtain ⟨el,er⟩ := advance_total (l:=u) (r:=v) (x:=i) (y:=j) (f:=u.pstate) (g:=v.pstate)
    (z:=u.regs.read 0) (z':=v.regs.read 0) (a:=u.regs.read 10) (a':=v.regs.read 10)
    (b:=u.regs.read 11) (b':=v.regs.read 11) (d:=u.regs.read 13) (d':=v.regs.read 13) path
  rw [eu] at el
  rw [ev] at er
  obtain ⟨a,ha,_⟩ := Core.Exec.run_exists (fun _ _ st => st) el
  obtain ⟨b,hb,_⟩ := Core.Exec.run_exists (fun _ _ st => st) er
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩
  intro a b hl hr
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) el a hl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) er b hr
  subst a b
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,savedE,savedE,rfl,rfl,rfl,rfl,rfl,?_⟩
  unfold advanceB advanceQ
  by_cases last : i+1 = j
  · simp only [last,BitVec.lt_irrefl,↓reduceIte]; exact ⟨rfl,rfl⟩
  · have lt : i+1 < j := by bv_omega
    simp only [last,lt,↓reduceIte]; exact ⟨rfl,rfl⟩

theorem carry_cursor (h : Relax.Entry l r) (c : Cursor i j l r)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y) :
    x.status = .Running ∧ y.status = .Running ∧
    x.regs.read 8 = i ∧ y.regs.read 8 = i+1 ∧ x.regs.read 9 = j ∧ y.regs.read 9 = j := by
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.bin_total h) x hl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.four_total h) y hr
  subst x y
  obtain ⟨_,_,_,_,p,q,t,w⟩ := c
  unfold Relax.afterB Relax.afterQ
  split <;> split <;> exact ⟨rfl,rfl,p,q,t,w⟩

theorem inserted (h : Relax.Entry l r) (room : Relax.Space l r N) (lt : Relax.improve l)
    (rel : Quad.Same N (model l) (model r)) (c : Cursor i j l r)
    (vl : Rel.ScratchRange.Valid (Relax.workB N) io l)
    (vr : Rel.ScratchRange.Valid (Relax.workQ N) io r)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y)
    (pl : Rel.Run Push.left Push.DB x u) (pr : Rel.Run Push.right Push.DQ y v) :
    Relax.Result l r u v N ∧ AtCursor u v i j := by
  have res := Relax.insert_scratch h room lt rel vl vr hl hr pl pr
  obtain ⟨eu,ev,_⟩ := (Relax.insert_after_relax h room lt rel hl hr).2.2.2 u v pl pr
  obtain ⟨_,_,p,q,t,w⟩ := carry_cursor h c hl hr
  refine ⟨res,.inl eu.next,ev.next,eu.live,ev.live,?_,?_,?_,?_⟩
  · exact (eu.preserved 8 (by decide) (by decide) (by decide) (by decide)).trans p
  · exact (ev.preserved 8 (by decide) (by decide) (by decide) (by decide)).trans q
  · exact (eu.preserved 9 (by decide) (by decide) (by decide) (by decide)).trans t
  · exact (ev.preserved 9 (by decide) (by decide) (by decide) (by decide)).trans w

theorem skipped (h : Relax.Entry l r) (no : ¬ Relax.improve l) (c : Cursor i j l r)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y) :
    x.mem = l.mem ∧ y.mem = r.mem ∧ AtCursor x y i j := by
  obtain ⟨p,q,_,ml,mr⟩ := Relax.skip_scratch h no hl hr
  exact ⟨ml,mr,.inr p,q,carry_cursor h c hl hr⟩

theorem after_insert (res : Relax.Result l r u v N) (c : AtCursor u v i j) (more : i < j)
    (hl : Rel.Run rust nextB u a) (hr : Rel.Run packed nextQ v b) :
    Next i j u v a b ∧ Quad.Same (N+1) (model a) (model b) ∧
    Relax.Frame (Relax.workB N) l a ∧ Relax.Frame (Relax.workQ N) r b := by
  have step := (join c more).2.2 a b hl hr
  refine ⟨step,?_,?_,?_⟩ <;> obtain ⟨ml,mr,_,_,ma,mb,_⟩ := step
  · rw [ma,mb]; exact res.heaps
  · intro z hz; rw [ml]; exact res.left z hz
  · intro z hz; rw [mr]; exact res.right z hz

#print axioms join
#print axioms inserted
#print axioms skipped
#print axioms after_insert

theorem Saved.chain (h : Saved l r) (g : Saved r v) : Saved l v :=
  ⟨h.1.trans g.1, fun k hk => (h.2 k hk).trans (g.2 k hk)⟩

theorem Saved.flip (h : Saved l r) : Saved r l :=
  ⟨h.1.symm, fun k hk => (h.2 k hk).symm⟩

theorem push_saved {pc : W} (e : Push.Effect x u pc) : Saved u x := by
  refine ⟨e.sp,?_⟩
  intro k hk
  exact e.preserved k (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)

theorem relax_saved (h : Relax.Entry l r) (s : Saved l r)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y) :
    Saved x y := by
  have sz := (Relax.relax_equiv h hl hr).1
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.bin_total h) x hl
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.four_total h) y hr
  subst x y
  constructor
  · unfold Relax.afterB Relax.afterQ
    split <;> split <;> exact s.1
  intro k hk
  by_cases e : k = 21
  · subst k; exact sz
  have ne (i : BitVec 5) (lt : i < 15) : k ≠ i := by bv_omega
  unfold Relax.afterB Relax.afterQ
  split <;> split <;>
    simp only [Relax.R,RegFile.read,ne 10 (by decide),ne 12 (by decide),
      ne 13 (by decide),e,↓reduceIte] <;> exact s.2 k hk

def exitObs : Rel.Obs := ⟨[8],0⟩

theorem last_edge {w : List Rel.ScratchRange} (step : Next i j u v a b)
    (last : i+1 = j) (s : Saved u v)
    (outside : ∀ z, ¬ Rel.ScratchRange.contains w l z → u.mem.read8 z = v.mem.read8 z) :
    exitObs.EqScratch w l a b := by
  obtain ⟨ml,mr,_,_,_,_,ix,iy,sa,sb,la,lb,_,_,_,pc⟩ := step
  rw [ite_eq_left last] at pc
  have saved := sa.chain (s.chain sb.flip)
  refine ⟨pc.1.trans pc.2.symm,la.trans lb.symm,?_,?_⟩
  · intro k hk
    simp only [exitObs,preservedRegs,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ix.trans iy.symm
    all_goals first | exact saved.1 | apply saved.2; decide
  · intro z _ hz
    unfold NoCompiler.ISA.AArch64.mem
    rw [ml,mr]; exact outside z hz

-- The caller may have other private slots live from earlier edges.
-- They must already be in its validated footprint at entry.
theorem last_insert {w : List Rel.ScratchRange}
    (h : Relax.Entry l r) (room : Relax.Space l r N) (lt : Relax.improve l)
    (rel : Quad.Same N (model l) (model r)) (c : Cursor i j l r)
    (more : i < j) (last : i+1 = j) (s : Saved l r)
    (vl : Rel.ScratchRange.Valid (Relax.workB N) io l)
    (vr : Rel.ScratchRange.Valid (Relax.workQ N) io r)
    (valid : Rel.ScratchRange.Valid w io l)
    (incL : ∀ z, Rel.ScratchRange.contains (Relax.workB N) l z → Rel.ScratchRange.contains w l z)
    (incR : ∀ z, Rel.ScratchRange.contains (Relax.workQ N) r z → Rel.ScratchRange.contains w l z)
    (outside : ∀ z, ¬ Rel.ScratchRange.contains w l z → l.mem.read8 z = r.mem.read8 z)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y)
    (pl : Rel.Run Push.left Push.DB x u) (pr : Rel.Run Push.right Push.DQ y v)
    (al : Rel.Run rust nextB u a) (ar : Rel.Run packed nextQ v b) :
    exitObs.EqScratch w l a b ∧ Quad.Same (N+1) (model a) (model b) ∧
    ∀ z, io l z → a.mem.read8 z = b.mem.read8 z := by
  obtain ⟨res,cur⟩ := inserted h room lt rel c vl vr hl hr pl pr
  obtain ⟨eu,ev,_⟩ := (Relax.insert_after_relax h room lt rel hl hr).2.2.2 u v pl pr
  have saved := (push_saved eu).chain ((relax_saved h s hl hr).chain (push_saved ev).flip)
  obtain ⟨step,heaps,_,_⟩ := after_insert res cur more al ar
  have frame : ∀ z, ¬ Rel.ScratchRange.contains w l z → u.mem.read8 z = v.mem.read8 z := by
    intro z hz
    rw [res.left z (fun p => hz (incL z p)),res.right z (fun p => hz (incR z p)),outside z hz]
  refine ⟨last_edge step last saved frame,heaps,?_⟩
  intro z hz
  rw [step.1,step.2.1]; exact frame z (valid.2 z hz)

theorem last_skip {w : List Rel.ScratchRange}
    (h : Relax.Entry l r) (no : ¬ Relax.improve l) (c : Cursor i j l r)
    (rel : Quad.Same N (model l) (model r))
    (more : i < j) (last : i+1 = j) (s : Saved l r)
    (valid : Rel.ScratchRange.Valid w io l)
    (outside : ∀ z, ¬ Rel.ScratchRange.contains w l z → l.mem.read8 z = r.mem.read8 z)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y)
    (al : Rel.Run rust nextB x a) (ar : Rel.Run packed nextQ y b) :
    exitObs.EqScratch w l a b ∧ Quad.Same N (model a) (model b) ∧
    ∀ z, io l z → a.mem.read8 z = b.mem.read8 z := by
  obtain ⟨ml,mr,cur⟩ := skipped h no c hl hr
  have step := (join cur more).2.2 a b al ar
  have frame : ∀ z, ¬ Rel.ScratchRange.contains w l z → x.mem.read8 z = y.mem.read8 z := by
    intro z hz; rw [ml,mr]; exact outside z hz
  refine ⟨last_edge step last (relax_saved h s hl hr) frame,?_,?_⟩
  · obtain ⟨_,_,_,_,ma,mb,_⟩ := step
    rw [ma,mb]
    have le := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.bin_total h) x hl
    have re := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.four_total h) y hr
    have bx : base x = base l := by rw [le,Relax.afterB]; split <;> rfl
    have by' : base y = base r := by rw [re,Relax.afterQ]; split <;> rfl
    unfold model atKey key addr at *
    rw [ml,mr,bx,by']; exact rel
  · intro z hz
    rw [step.1,step.2.1]; exact frame z (valid.2 z hz)

#print axioms last_skip
#print axioms last_insert
end London.CSR
