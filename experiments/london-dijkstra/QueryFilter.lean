import QueryPop
namespace London.Search
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

structure Valid (s : State) : Prop where
  ok : node s < CSR.nodes s
  ptr : s.mem.canRead (Relax.costSlot s) 8 = true
  read : s.mem.canRead (Tables.atNode s (cost s)) 8 = true
  trace : s.mem.canRead (Tables.off s 0xffffffffffffff88) 8 = true
  off : flag s = 0
  first : node s + 4 ≤ CSR.limit s
  last : node s + 5 ≤ CSR.limit s

def freshState (s : State) :=
  if node s = dst s then
    T s 0x225a84 (cmp (node s) (dst s)) (flag s) (s.regs.read 9) (settled s+1) (du s)
  else T s 0x2259c4 (cmp (node s+5) (CSR.limit s)) (node s+4) (node s+5) (settled s+1) (du s)

def staleState (s : State) (f : PState) :=
  T s 0x225870 f (record s) (s.regs.read 9) (settled s) (du s)
def test (q : Bool) (s : State) :=
  if q then cmp (du s) (Pop.w32 (record s)) else cmp (record s) (du s)
def current (q : Bool) (s : State) := if q then Pop.w32 (record s) else record s

variable {q : Bool} {s : State}
theorem prefixSteps (h : Valid s) :
    Steps filterD (code q) (start s 0x225910)
      (T s 0x225928 (test q s) (record s) (s.regs.read 9) (settled s) (du s)) := by
  apply Steps.trans (step910.trans step914)
  simp only [carry,h.ok,not_true,↓reduceIte]
  apply Steps.trans (step918.trans ((step91c h.ptr).trans (step920 h.read)))
  cases q
  · exact old924
  · exact new924

theorem fresh_steps (h : Valid s) {f : PState} :
    Exec (code q) NoCompiler.Perm.top filterD (· = freshState s)
      (T s 0x22592c f (record s) (s.regs.read 9) (settled s) (du s)) := by
  apply (step92c h.trace).trans (step930.trans step934) _
  have off : s.mem.read64 (Tables.off s 0xffffffffffffff88) ≠ 1 := by
    change flag s ≠ 1; rw [h.off]; decide
  simp only [Tables.ne_test]
  rw [ite_eq_left off]
  apply step9a0.trans (step9a4.trans step9a8) _
  simp only [CSR.equal]
  by_cases dest : node s = dst s
  · simp only [dest,↓reduceIte]
    refine .done ⟨fun p => (by decide : ¬ filterD.mem 0x225a84) p.1,?_⟩
    simp only [freshState,dest,↓reduceIte]
  · simp only [dest,↓reduceIte]
    apply step9ac.trans (step9b0.trans step9b4) _
    simp only [higher,h.first,not_true,↓reduceIte]
    apply step9b8.trans (step9bc.trans step9c0) _
    simp only [higher,h.last,not_true,↓reduceIte]
    refine .done ⟨fun p => (by decide : ¬ filterD.mem 0x2259c4) p.1,?_⟩
    simp only [freshState,dest,↓reduceIte]

theorem result {t : State} (h : Valid s) (pc : s.pc = 0x225910) (live : s.status = .Running)
    (run : Rel.Run (code q) filterD s t) :
    t = if current q s = du s then freshState s else staleState s (test q s) := by
  refine Core.Exec.run_all (Q := fun t => t = if current q s = du s then freshState s else staleState s (test q s)) (fun _ _ _ _ st => st) ?_ t run
  conv => rhs; rw [← normal pc live]
  apply (prefixSteps h).trans step928 _
  have branch : (ConditionHolds .NE (test q s) = true) = (current q s ≠ du s) := by
    cases q <;> simp only [test,current,Bool.false_eq_true,↓reduceIte,Tables.ne_test]
    exact propext ne_comm
  simp only [branch]
  by_cases e : current q s = du s
  · simp only [e,ne_eq,not_true,↓reduceIte]
    exact fresh_steps h
  · simp only [ne_eq,e,not_false_eq_true,↓reduceIte]
    exact .done ⟨fun p => (by decide : ¬ filterD.mem 0x225870) p.1,rfl⟩
end London.Search

namespace London.Query
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Search
set_option maxHeartbeats 1500000

variable {P : Plan} {s l r u v : State}

structure Lookup (d : CSR.Layout) (l r : State) : Prop where
  validL : Search.Valid l
  validR : Search.Valid r
  member : d.live (node l)
  slotL : Tables.atNode l (cost l) = d.distance (node l)
  slotR : Tables.atNode r (cost r) = d.packed (node r)

def LookupSafe (P : Plan) :=
  ∀ s l r, Reach P s l r → At 0x225910 l r → Lookup (P.layout s) l r

theorem filtered {p : W} {f g : PState} {x y x' y' t z : W}
    (data : Data P s (size l) l r) :
    Data P s (size (T l p f x y t z)) (T l p f x y t z) (T r p g x' y' t z) := by
  refine ⟨⟨⟨data.inv.1.1,?_⟩,data.inv.2⟩,data.records⟩
  intro k hk
  have same := data.inv.1.2 k hk
  simp only [T,RegFile.read] at same ⊢
  rw [same]
  simp only [show k ≠ 8 by bv_omega,show k ≠ 9 by bv_omega,↓reduceIte]

theorem filter_ok (safe : LookupSafe P) : Obligation P .filter := by
  intro s l r u v h e pl pr cut left right
  cases cut with
  | filter pc data key =>
    have ok := safe s l r ⟨h,e,pl,pr⟩ pc
    have nodeEq : node l = node r := data.inv.1.2 19 (by decide)
    have dstEq : dst l = dst r := data.inv.1.2 23 (by decide)
    have live : settled l = settled r := data.inv.1.2 15 (by decide)
    have dist : du l = du r := congrArg (fun x : W => x >>> 32) key
    have matchCost : current false l = current true r := by
      change record l = Pop.w32 (record r)
      unfold record
      rw [ok.slotL,ok.slotR,← nodeEq]
      exact (data.records _ ok.member).1
    have hl := Search.result (q:=false) ok.validL pc.left pc.liveL
      (localRun (c:=rust) (by decide +kernel) left)
    have hr := Search.result (q:=true) ok.validR pc.right pc.liveR
      (localRun (c:=packed) (by decide +kernel) right)
    subst u v
    rw [matchCost,dist]
    split
    · unfold freshState
      rw [← nodeEq,← dstEq,← live,← dist]
      split
      · exact ⟨.result,.result (pc:=0x225a84) ⟨rfl,rfl,rfl,rfl⟩ (.inl rfl) (filtered data)⟩
      · have plus : node l+5 = node l+4+1 := by bv_omega
        exact ⟨.row,.row (i:=node l+4) ⟨rfl,rfl,rfl,plus⟩ ⟨rfl,rfl,rfl,plus⟩ (filtered data)⟩
    · unfold staleState
      rw [← live,← dist]
      exact ⟨.header,.header ⟨rfl,rfl,rfl,rfl⟩ (filtered data)⟩

#print axioms filter_ok
end London.Query
