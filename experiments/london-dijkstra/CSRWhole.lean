import CSRSplit
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 2000000

-- Safety obligations at reachable instruction boundaries. There are no
-- supplied executions, control-flow splits or output equalities here.
structure Capacity (s : State) (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (d : Layout) (l r : State) (N : Nat) : Prop where
  room : Relax.Space l r N
  other : OtherSlots d l r N
  vl : Rel.ScratchRange.Valid (Relax.workB N) io l
  vr : Rel.ScratchRange.Valid (Relax.workQ N) io r
  il : ∀ z, Rel.ScratchRange.contains (Relax.workB N) l z → Rel.ScratchRange.contains work s z
  ir : ∀ z, Rel.ScratchRange.contains (Relax.workQ N) r z → Rel.ScratchRange.contains work s z

structure SafeRow (s : State) (work : List Rel.ScratchRange) (io : Rel.Footprint)
    (d : Layout) (left right : State) : Prop where
  valid : Rel.ScratchRange.Valid work io s
  relax : ∀ l r i j, Prefix rust wholeB left l → Prefix packed wholeQ right r →
    Cursor i j l r → i < j → Access d l r ∧
    (Relax.improve l → Capacity s work io d l r (size l))
  load : ∀ l r i j, Prefix rust wholeB left l → Prefix packed wholeQ right r →
    ReadyLoad l r i j → i < j → Valid l i ∧ Valid r i ∧ PublicWord s io (loc l (offset l i))

variable {s l r x y u v a b p q L R : State} {work : List Rel.ScratchRange}
  {io : Rel.Footprint} {d : Layout} {i j : W} {N M : Nat}

theorem split_round (safe : SafeRow s work io d L R)
    (pl : Prefix rust wholeB L l) (pr : Prefix packed wholeQ R r)
    (left : Rel.Run rust wholeB l a) (right : Rel.Run packed wholeQ r b)
    (more : i < j) (c : Cursor i j l r) :
    ∃ K p q, Round d s work io i j (size l) K l r p q ∧
      Prefix rust wholeB L p ∧ Prefix packed wholeQ R q ∧
      Rel.Run rust wholeB p a ∧ Rel.Run packed wholeQ q b := by
  obtain ⟨access,cap⟩ := safe.relax _ _ _ _ pl pr c more
  obtain ⟨x,hl,px,tx⟩ := split_run relaxSliceB pl left
  obtain ⟨y,hr,py,ty⟩ := split_run relaxSliceQ pr right
  have repair : ∃ K u v, Repair s work io l r x y (size l) K u v ∧
      Prefix rust wholeB L u ∧ Prefix packed wholeQ R v ∧
      Rel.Run rust wholeB u a ∧ Rel.Run packed wholeQ v b := by
    by_cases lt : Relax.improve l
    · obtain ⟨room,_,vl,vr,il,ir⟩ := cap lt
      obtain ⟨u,pu,uu,tu⟩ := split_run pushSliceB px tx
      obtain ⟨v,pv,vv,tv⟩ := split_run pushSliceQ py ty
      exact ⟨_,_,_,.push lt room vl vr il ir pu pv,uu,vv,tu,tv⟩
    · exact ⟨_,_,_,.skip lt,px,py,tx,ty⟩
  obtain ⟨K,u,v,rep,pu,pv,tu,tv⟩ := repair
  obtain ⟨p,ap,pp,tp⟩ := split_run advanceSliceB pu tu
  obtain ⟨q,aq,pq,tq⟩ := split_run advanceSliceQ pv tv
  exact ⟨K,p,q,.edge more access (fun lt => (cap lt).other) hl hr rep ap aq,pp,pq,tp,tq⟩

def Back (a b : State) :=
  a.pc = 0x225870 ∧ b.pc = 0x225870 ∧ a.status = .Running ∧ b.status = .Running

theorem round_exit (run : Round d s work io i j N M l r p q)
    (c : Cursor i j l r) (inv : Inv s work N l r) (old : Records d l.mem r.mem)
    (sz : size l = N) :
    p.regs.read 29 = l.regs.read 29 ∧ size p = M ∧ (i+1 = j → Back p q) := by
  obtain ⟨more,access,_,hl,hr,repair,al,ar⟩ := run
  have h := access.entry c inv.1 old
  obtain ⟨cur,_⟩ := repair_inv h c hl hr repair inv
  obtain ⟨_,_,np,_,_,_,_,_,sp,_,lp,lq,_,_,_,pc⟩ := (join cur more).2.2 p q al ar
  have fp : ∀ t, Rel.Run Relax.rust Relax.DB l t → t.regs.read 29 = l.regs.read 29 := by
    intro t ht
    have e := Core.Exec.run_all (fun _ _ _ _ st => st) (Relax.bin_total h) t ht
    rw [e,Relax.afterB]; split <;> rfl
  refine ⟨?_,?_,fun last => by rw [ite_eq_left last] at pc; exact ⟨pc.1,pc.2,lp,lq⟩⟩
  · rw [sp.2 29 (by decide)]
    cases repair with
    | skip => exact fp _ hl
    | push lt room _ _ _ _ pl pr =>
      have post := (Relax.insert_after_relax h room lt inv.2.1 hl hr).2.2.2 _ _ pl pr
      exact ((push_saved post.1).2 29 (by decide)).trans (fp _ hl)
  unfold size
  rw [np]
  cases repair with
  | skip no =>
    rw [(Relax.skip_scratch h no hl hr).2.2.1]
    exact sz
  | push lt room _ _ _ _ pl pr =>
    obtain ⟨agree,_,_,post⟩ := Relax.insert_after_relax h room lt inv.2.1 hl hr
    have yes := agree.2
    rw [ite_eq_left lt] at yes
    obtain ⟨_,_,_,_,_,inc,_⟩ := yes
    rw [(post _ _ pl pr).1.sameSize,inc]
    exact room.lroom.inc

-- Construct a finite decomposition from the two enclosing runs. The
-- recursion decreases by one edge even when no insertion takes place.
theorem decompose {l r : State} {i : W} (safe : SafeRow s work io d L R)
    (pl : Prefix rust wholeB L l) (pr : Prefix packed wholeQ R r)
    (left : Rel.Run rust wholeB l a) (right : Rel.Run packed wholeQ r b)
    (more : i < j) (c : Cursor i j l r) (stride : r.regs.read 0 = nodes r+5)
    (inv : Inv s work (size l) l r) (old : Records d l.mem r.mem) :
    Rows d s work io j (size a) a b i (size l) l r ∧ Back a b ∧ a.regs.read 29 = l.regs.read 29 := by
  obtain ⟨K,p,q,run,pp,pq,tp,tq⟩ := split_round safe pl pr left right more c
  obtain ⟨fp,sz,finish⟩ := round_exit run c inv old rfl
  by_cases last : i+1 = j
  · obtain ⟨ep,eq,lp,lq⟩ := finish last
    have ea := stop_run (fun hd => (by decide : ¬ wholeB.mem 0x225870) (ep ▸ hd.1)) tp
    have eb := stop_run (fun hd => (by decide : ¬ wholeQ.mem 0x225870) (eq ▸ hd.1)) tq
    subst a b
    rw [sz]
    exact ⟨.last last run,⟨ep,eq,lp,lq⟩,fp⟩
  · obtain ⟨records,out,ready,_⟩ := round_inv run c stride inv old
    have next : i+1 < j := by bv_omega
    obtain ⟨vl,vr,pub⟩ := safe.load _ _ _ _ pp pq (ready last) next
    obtain ⟨u,lu,pu,tu⟩ := split_run loadSliceB pp tp
    obtain ⟨v,lv,pv,tv⟩ := split_run loadSliceQ pq tq
    have load : Load s io p q u v (i+1) := ⟨vl,vr,pub,lu,lv⟩
    obtain ⟨c',z',inv',ml,mr⟩ := load_inv safe.valid (ready last) load out
    have su : size u = K ∧ u.regs.read 29 = p.regs.read 29 := by
      obtain ⟨el,_⟩ := edge_total (z:=p.regs.read 0) (a:=p.regs.read 10)
        (b:=p.regs.read 11) (d:=p.regs.read 13) (f:=p.pstate) (g:=q.pstate) (y:=j)
        (a':=q.regs.read 10) (b':=q.regs.read 11) (d':=q.regs.read 13) vl vr
      rw [(ready last).startL] at el
      rw [Core.Exec.run_all (fun _ _ _ _ st => st) el u lu]
      exact ⟨sz,rfl⟩
    rw [← su.1] at inv' run
    obtain ⟨rest,back,frame⟩ := decompose safe pu pv tu tv next c' z' inv' (by rw [ml,mr]; exact records)
    exact ⟨.next last run load rest,back,frame.trans (su.2.trans fp)⟩
termination_by j.toNat - i.toNat
decreasing_by
  simp [BitVec.lt_def,BitVec.toNat_add] at more ⊢
  omega

#print axioms split_round
#print axioms decompose
end London.CSR
