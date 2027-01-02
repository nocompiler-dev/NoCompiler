import CSRJoin
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 1000000

-- The scratch footprint is frozen at the row entry, including across pushes.
variable {s l r x y u v a b : State} {work : List Rel.ScratchRange} {io : Rel.Footprint}
  {i j : W} {N M : Nat}

def Inv (s : State) (work : List Rel.ScratchRange) (N : Nat) (l r : State) :=
  Saved l r ∧ Quad.Same N (model l) (model r) ∧
  ∀ z, ¬ Rel.ScratchRange.contains work s z → l.mem.read8 z = r.mem.read8 z

-- Fixed addresses for the original distance and predecessor arrays and
-- the packed records. Only reachable nodes have meaningful predecessors.
structure Layout where
  live : W → Prop
  distance : W → W
  parent : W → W
  packed : W → W

def Records (d : Layout) (lm rm : Memory) :=
  ∀ k, d.live k →
    lm.read64 (d.distance k) = Pop.w32 (rm.read64 (d.packed k)) ∧
    (lm.read64 (d.distance k) ≠ 0xffffffff →
      lm.read64 (d.parent k) = (Quad.high (rm.read64 (d.packed k))).zeroExtend 64)

variable {d : Layout}

-- Local allocation and access facts only. No equality of table contents.
structure Access (d : Layout) (l r : State) : Prop where
  live : d.live (Relax.node l)
  cost : Relax.slot l (Relax.cost l) = d.distance (Relax.node l)
  prev : Relax.slot l (Relax.prev l) = d.parent (Relax.node l)
  packed : Relax.slot r (Relax.table r) = d.packed (Relax.node l)
  llive : l.status = .Running
  rlive : r.status = .Running
  fits : Relax.parent l = (Quad.low (Relax.parent l)).zeroExtend 64
  cptr : l.mem.canRead (Relax.costSlot l) 8 = true
  pptr : l.mem.canRead (Relax.prevSlot l) 8 = true
  cr : l.mem.canRead (Relax.slot l (Relax.cost l)) 8 = true
  cw : l.mem.canWrite (Relax.slot l (Relax.cost l)) 8 = true
  pw : l.mem.canWrite (Relax.slot l (Relax.prev l)) 8 = true
  qr : r.mem.canRead (Relax.slot r (Relax.table r)) 8 = true
  qw : r.mem.canWrite (Relax.slot r (Relax.table r)) 8 = true
  separate : Relax.Apart (Relax.slot l (Relax.cost l)) (Relax.slot l (Relax.prev l))

theorem Access.entry (h : Access d l r) (c : Cursor i j l r)
    (saved : Saved l r) (records : Records d l.mem r.mem) : Relax.Entry l r := by
  refine ⟨c.1,c.2.1,h.llive,h.rlive,c.2.2.2.1,saved.2 19 (by decide),h.fits,
    saved.2 28 (by decide),c.2.2.1,saved.2 21 (by decide),?_,h.cptr,h.pptr,
    h.cr,h.cw,h.pw,h.qr,h.qw,h.separate⟩
  unfold Relax.originalCost Relax.previousWord
  rw [h.cost,h.packed]
  exact (records _ h.live).1

def Disjoint (w : List Rel.ScratchRange) (s : State) (p : W) :=
  ∀ b : W, b < 8 → ¬ Rel.ScratchRange.contains w s (p+b)

structure OtherSlots (d : Layout) (l r : State) (N : Nat) : Prop where
  other : ∀ k, d.live k → k ≠ Relax.node l →
    Disjoint (Relax.workB N) l (d.distance k) ∧ Disjoint (Relax.workB N) l (d.parent k) ∧
    Disjoint (Relax.workQ N) r (d.packed k)

theorem word_eq {m m' : Memory} {p : W}
    (byte : ∀ b : W, b < 8 → m.read8 (p+b) = m'.read8 (p+b)) :
    m.read64 p = m'.read64 p := by
  unfold Memory.read64
  rw [byte 0#64 (by decide),byte 1#64 (by decide),byte 2#64 (by decide),byte 3#64 (by decide),
      byte 4#64 (by decide),byte 5#64 (by decide),byte 6#64 (by decide),byte 7#64 (by decide)]

theorem preserve_records (h : Access d l r) (other : OtherSlots d l r N)
    (res : Relax.Result l r u v N) (old : Records d l.mem r.mem) :
    Records d u.mem v.mem := by
  intro k hk
  by_cases e : k = Relax.node l
  · subst k
    rw [← h.cost,← h.prev,← h.packed]
    exact ⟨res.costL.trans res.costR.symm,fun _ => res.parentL.trans res.parentR.symm⟩
  · obtain ⟨dc,dp,dq⟩ := other.other k hk e
    rw [word_eq (fun b hb => res.left _ (dc b hb)),word_eq (fun b hb => res.left _ (dp b hb)),
      word_eq (fun b hb => res.right _ (dq b hb))]
    exact old k hk

-- Local safety and the actual runs. No heap correspondence or output
-- equality is required from an intermediate state.
inductive Repair (s : State) (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (l r x y : State) (N : Nat) : Nat → State → State → Prop
  | skip (no : ¬ Relax.improve l) : Repair s work io l r x y N N x y
  | push {u v : State} (lt : Relax.improve l) (room : Relax.Space l r N)
      (vl : Rel.ScratchRange.Valid (Relax.workB N) io l)
      (vr : Rel.ScratchRange.Valid (Relax.workQ N) io r)
      (il : ∀ z, Rel.ScratchRange.contains (Relax.workB N) l z → Rel.ScratchRange.contains work s z)
      (ir : ∀ z, Rel.ScratchRange.contains (Relax.workQ N) r z → Rel.ScratchRange.contains work s z)
      (pl : Rel.Run Push.left Push.DB x u) (pr : Rel.Run Push.right Push.DQ y v) :
      Repair s work io l r x y N (N+1) u v

theorem repair_inv (h : Relax.Entry l r) (c : Cursor i j l r)
    (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y)
    (run : Repair s work io l r x y N M u v) (inv : Inv s work N l r) :
    AtCursor u v i j ∧ Inv s work M u v := by
  obtain ⟨saved,heaps,out⟩ := inv
  have mid := relax_saved h saved hl hr
  cases run with
  | push lt room vl vr il ir pl pr =>
    obtain ⟨res,cur⟩ := inserted h room lt heaps c vl vr hl hr pl pr
    obtain ⟨eu,ev,_⟩ := (Relax.insert_after_relax h room lt heaps hl hr).2.2.2 _ _ pl pr
    refine ⟨cur,(push_saved eu).chain (mid.chain (push_saved ev).flip),res.heaps,?_⟩
    intro z hz
    rw [res.left z (fun p => hz (il z p)),res.right z (fun p => hz (ir z p)),out z hz]
  | skip no =>
    obtain ⟨ml,mr,cur⟩ := skipped h no c hl hr
    refine ⟨cur,mid,?_,fun z hz => by rw [ml,mr,out z hz]⟩
    have le := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.bin_total h) x hl
    have re := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.four_total h) y hr
    have bx : base x = base l := by rw [le,Relax.afterB]; split <;> rfl
    have by' : base y = base r := by rw [re,Relax.afterQ]; split <;> rfl
    unfold model atKey key addr at heaps ⊢
    rw [ml,mr,bx,by']; exact heaps

-- Edge loading must start from the two actual states left by advance.
structure ReadyLoad (a b : State) (i j : W) : Prop where
  startL : E a 0x2259e4 a.pstate (a.regs.read 0) i j (a.regs.read 10)
    (a.regs.read 11) (a.regs.read 13) = a
  startR : E b 0x2259dc b.pstate (nodes b+5) i j (b.regs.read 10)
    (b.regs.read 11) (b.regs.read 13) = b

structure Load (s : State) (io : Rel.Footprint) (a b l r : State) (i : W) : Prop where
  left : Valid a i
  right : Valid b i
  inputBytes : ∀ t : W, t < 8 → io s (loc a (offset a i) + t)
  runL : Rel.Run rust DB a l
  runR : Rel.Run packed DQ b r

theorem load_inv (valid : Rel.ScratchRange.Valid work io s) (ready : ReadyLoad a b i j) (h : Load s io a b l r i) (inv : Inv s work N a b) :
    Cursor i j l r ∧ r.regs.read 0 = nodes r+5 ∧ Inv s work N l r ∧ l.mem = a.mem ∧ r.mem = b.mem := by
  have ptr : input a = input b := inv.1.2 20 (by decide)
  have len : nodes a = nodes b := inv.1.2 27 (by decide)
  have edge : word a i = word b i := by
    unfold word loc offset
    rw [← ptr,← len]
    exact word_eq (fun t ht => inv.2.2 _ (valid.2 _ (h.inputBytes t ht)))
  obtain ⟨el,er⟩ := edge_total (z:=a.regs.read 0) (a:=a.regs.read 10)
    (b:=a.regs.read 11) (d:=a.regs.read 13) (f:=a.pstate) (g:=b.pstate) (y:=j)
    (a':=b.regs.read 10) (b':=b.regs.read 11) (d':=b.regs.read 13) h.left h.right
  rw [ready.startL] at el
  rw [ready.startR] at er
  have le := Core.Exec.run_all (fun _ _ _ _ st => st) el l h.runL
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) er r h.runR
  subst l r
  exact ⟨cursor edge,rfl,⟨savedE.chain (inv.1.chain savedE.flip),inv.2⟩,rfl,rfl⟩

inductive Round (d : Layout) (s : State) (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (i j : W) (N K : Nat) (l r p q : State) : Prop
  | edge {x y u v : State}
      (more : i < j) (access : Access d l r) (apart : Relax.improve l → OtherSlots d l r N)
      (hl : Rel.Run Relax.rust Relax.DB l x) (hr : Rel.Run Relax.packed Relax.DQ r y)
      (repair : Repair s work io l r x y N K u v)
      (al : Rel.Run rust nextB u p) (ar : Rel.Run packed nextQ v q)

theorem stride (h : Relax.Entry l r) (z : r.regs.read 0 = nodes r+5)
    (hr : Rel.Run Relax.packed Relax.DQ r y) :
    y.regs.read 0 = nodes y+5 := by
  have re := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.four_total h) y hr
  rw [re,Relax.afterQ]; split <;> exact z

theorem ready_next (step : Next i j u v a b) (z : v.regs.read 0 = nodes v+5)
    (more : i+1 ≠ j) : ReadyLoad a b (i+1) j := by
  obtain ⟨_,_,_,_,_,_,ix,iy,_,sb,la,lb,ja,jb,zero,pc⟩ := step
  rw [ite_eq_right more] at pc
  have ea := normalize a la
  have eb := normalize b lb
  have same : nodes b = nodes v := sb.2 27 (by decide)
  rw [pc.1,ix,ja] at ea
  rw [pc.2,iy,jb,zero,z,← same] at eb
  exact ⟨ea,eb⟩

theorem round_inv (run : Round d s work io i j N M l r a b)
    (c : Cursor i j l r) (z : r.regs.read 0 = nodes r+5) (inv : Inv s work N l r) :
    Records d l.mem r.mem → Records d a.mem b.mem ∧ Inv s work M a b ∧ (i+1 ≠ j → ReadyLoad a b (i+1) j) ∧ (i+1 = j → exitObs.EqScratch work s a b) := by
  intro old
  obtain ⟨more,access,apart,hl,hr,repair,al,ar⟩ := run
  have h := access.entry c inv.1 old
  obtain ⟨cur,mid⟩ := repair_inv h c hl hr repair inv
  have step := (join cur more).2.2 a b al ar
  have records : Records d a.mem b.mem := by
    rw [step.1,step.2.1]
    cases repair with
    | skip no =>
      obtain ⟨ml,mr,_⟩ := skipped h no c hl hr
      rw [ml,mr]; exact old
    | push lt room vl vr _ _ pl pr =>
      exact preserve_records access (apart lt)
        (Relax.insert_scratch h room lt inv.2.1 vl vr hl hr pl pr) old
  have zv : _ := stride h z hr
  refine ⟨records,?_,ready_next step ?_,fun last => last_edge step last mid.1 mid.2.2⟩
  · obtain ⟨ml,mr,_,_,ma,mb,_,_,sa,sb,_⟩ := step
    refine ⟨sa.chain (mid.1.chain sb.flip),?_,fun t hz => by rw [ml,mr,mid.2.2 t hz]⟩
    rw [ma,mb]; exact mid.2.1
  · cases repair with
    | skip => exact zv
    | push lt room _ _ _ _ pl pr =>
      obtain ⟨_,ev,_⟩ := (Relax.insert_after_relax h room lt inv.2.1 hl hr).2.2.2 _ _ pl pr
      unfold nodes at *
      rw [ev.preserved 0 (by decide) (by decide) (by decide) (by decide),
        ev.preserved 27 (by decide) (by decide) (by decide) (by decide)]
      exact zv

inductive Rows (d : Layout) (s : State) (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (j : W) (M : Nat) (a b : State) : W → Nat → State → State → Prop
  | last {i : W} {N : Nat} {l r : State} (done : i+1 = j) (run : Round d s work io i j N M l r a b) :
      Rows d s work io j M a b i N l r
  | next {i : W} {N K : Nat} {l r p q l' r' : State} (more : i+1 ≠ j) (run : Round d s work io i j N K l r p q)
      (load : Load s io p q l' r' (i+1)) (rest : Rows d s work io j M a b (i+1) K l' r') :
      Rows d s work io j M a b i N l r

theorem rows_equiv (valid : Rel.ScratchRange.Valid work io s)
    (runs : Rows d s work io j M a b i N l r)
    (c : Cursor i j l r) (z : r.regs.read 0 = nodes r+5) (inv : Inv s work N l r) :
    Records d l.mem r.mem → Records d a.mem b.mem ∧
    exitObs.EqScratch work s a b ∧ Quad.Same M (model a) (model b) ∧ Saved a b ∧
    ∀ z, io s z → a.mem.read8 z = b.mem.read8 z := by
  induction runs with
  | last done run =>
    intro old
    obtain ⟨records,out,_,eq⟩ := round_inv run c z inv old
    exact ⟨records,eq done,out.2.1,out.1,fun z hz => out.2.2 z (valid.2 z hz)⟩
  | next more run load _ ih =>
    intro old
    obtain ⟨records,out,ready,_⟩ := round_inv run c z inv old
    obtain ⟨c',z',inv',ml,mr⟩ := load_inv valid (ready more) load out
    exact ih c' z' inv' (by rw [ml,mr]; exact records)

#print axioms Access.entry
#print axioms preserve_records
#print axioms round_inv
#print axioms repair_inv
#print axioms load_inv
#print axioms rows_equiv
end London.CSR
