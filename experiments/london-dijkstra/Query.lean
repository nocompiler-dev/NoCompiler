import FilterSteps
namespace London.Query
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- Include the three result stores and stop immediately before timekeeping.
def rust : Code := ⟨Tables.rust.base, Tables.rust.words ++
  #[0x910006f7#32,0x8b180d33#32,0xa9005e68#32,0xf9000a6f#32]⟩
def packed : Code := ⟨Tables.packed.base, Tables.packed.words ++
  #[0x910006f7#32,0x8b180d33#32,0xa9005e68#32,0xf9000a6f#32]⟩

inductive Phase where
  | init | pop | filter | row | header | result
  deriving DecidableEq

def Phase.dom (quad : Bool) : Phase → Dom
  | .init => Tables.DT ++ [(0x225868,8)]
  | .pop => if quad then Pop.D else [(0x22587c,148)]
  | .filter => Search.filterD
  | .row => if quad then CSR.wholeQ else CSR.wholeB
  | .header => CSR.backD
  | .result => [(0x225a84,196)]

def domain (q : Bool) : Dom :=
  [.init,.pop,.filter,.row,.header,.result].flatMap (Phase.dom q)

-- The excluded timestamp branch must be unreachable for trace=0.
def obs : Rel.Obs := ⟨[8,15],0⟩

structure Plan where
  work : List Rel.ScratchRange
  io : Rel.Footprint
  layout : State → CSR.Layout
  allowed : State → Prop

def Pre (P : Plan) (s : State) :=
  P.allowed s ∧ Search.flag s = 0 ∧ Rel.ScratchRange.Valid P.work P.io s

-- All loop cuts retain the same scratch set, observed bytes, caller
-- registers, decoded tables, settled count and heap contents.
structure Data (P : Plan) (s : State) (N : Nat) (l r : State) : Prop where
  inv : CSR.Inv s P.work N l r
  records : CSR.Records (P.layout s) l.mem r.mem

structure At (pc : W) (l r : State) : Prop where
  left : l.pc = pc
  right : r.pc = pc
  liveL : l.status = .Running
  liveR : r.status = .Running

inductive Cut (P : Plan) (s : State) : Phase → State → State → Prop
  | init (entry : At 0x225850 s s) : Cut P s .init s s
  | pop {l r N} (atPC : At 0x22587c l r) (data : Data P s (N+1) l r)
      (sz : (count l).toNat = N+1) (same : count l = count r) : Cut P s .pop l r
  | filter {l r} (atPC : At 0x225910 l r) (data : Data P s (size l) l r)
      (key : l.regs.read 8 = r.regs.read 8) : Cut P s .filter l r
  | row {l r i} (lstart : CSR.Start l i) (rstart : CSR.Start r i)
      (data : Data P s (size l) l r) : Cut P s .row l r
  | header {l r} (atPC : At 0x225870 l r) (data : Data P s (size l) l r) :
      Cut P s .header l r
  | result {l r pc} (atPC : At pc l r) (exitPC : pc = 0x225a84 ∨ pc = 0x225a88)
      (data : Data P s (size l) l r) : Cut P s .result l r

def Post (P : Plan) (s : State) (phase : Phase) (l r : State) :=
  if phase = .result then At 0x225b48 l r ∧ obs.EqScratch P.work s l r
  else ∃ next, Cut P s next l r

def Obligation (P : Plan) (phase : Phase) :=
  ∀ s l r u v, Pre P s → Rel.RelEntry (domain false) (domain true) s →
    CSR.Prefix rust (domain false) s l → CSR.Prefix packed (domain true) s r →
    Cut P s phase l r → Rel.Run rust (Phase.dom false phase) l u →
    Rel.Run packed (Phase.dom true phase) r v → Post P s phase u v

theorem inside (q : Bool) (p : Phase) : Machine.Dom.sub (Phase.dom q p) (domain q) := by
  apply Machine.Dom.sub_of_ranges
  cases p <;> cases q <;> decide

theorem active {P : Plan} {s l r : State} {p : Phase} (c : Cut P s p l r) :
    InD (Phase.dom false p) l := by
  cases c with
  | row h _ _ => exact ⟨by rw [h.pc]; decide,h.running⟩
  | result h e _ =>
    refine ⟨?_,h.liveL⟩
    rw [h.left]; rcases e with rfl | rfl <;> decide
  | init h | pop h _ _ _ | filter h _ _ | header h _ => exact ⟨by rw [h.left]; decide,h.liveL⟩

-- Split a bounded run at the first cut exit. The left side always
-- consumes an instruction, so even a cycle of stale keys decreases fuel.
theorem splitN {c : Code} {part all : Dom} (sub : Machine.Dom.sub part all)
    {n : Nat} {l a : State}
    (run : Core.Run.N (Step c NoCompiler.Perm.top) (InD all) n l a) :
    ∃ u k, Rel.Run c part l u ∧ CSR.Prefix c all l u ∧
      Core.Run.N (Step c NoCompiler.Perm.top) (InD all) k u a ∧
      k ≤ n ∧ (InD part l → k < n) := by
  induction run with
  | done out =>
    have h := fun (d : InD part _) => out ⟨sub _ d.1,d.2⟩
    exact ⟨_,_,.done h,.refl _,.done out,Nat.le_refl _,fun d => (h d).elim⟩
  | @step n l x a hd st rest ih =>
    by_cases here : InD part l
    · obtain ⟨u,k,front,pre,tail,le,_⟩ := ih
      exact ⟨u,k,.step here st front,.step hd st pre,tail,by omega,fun _ => by omega⟩
    · exact ⟨l,n+1,.done here,.refl _,.step hd st rest,Nat.le_refl _,fun d => (here d).elim⟩

theorem simulate {P : Plan} (casesOk : ∀ phase, Obligation P phase)
    {s a b : State} (ok : Pre P s) (entry : Rel.RelEntry (domain false) (domain true) s)
    {n : Nat} {p : Phase} {l r : State}
    (pl : CSR.Prefix rust (domain false) s l) (pr : CSR.Prefix packed (domain true) s r)
    (cut : Cut P s p l r)
    (left : Core.Run.N (Step rust NoCompiler.Perm.top) (InD (domain false)) n l a)
    (right : Rel.Run packed (domain true) r b) : At 0x225b48 a b ∧ obs.EqScratch P.work s a b := by
  obtain ⟨u,k,lu,pu,ua,_,less⟩ := splitN (inside false p) left
  obtain ⟨m,rt⟩ := Core.Run.toN right
  obtain ⟨v,_,rv,pv,vb,_,_⟩ := splitN (inside true p) rt
  have post := casesOk p s l r u v ok entry pl pr cut lu rv
  unfold Post at post
  split at post
  · obtain ⟨h,eq⟩ := post
    have ea := CSR.stop_run (fun hd => (by decide : ¬ (domain false).mem 0x225b48)
      (h.left ▸ hd.1)) (Core.Run.ofN ua)
    have eb := CSR.stop_run (fun hd => (by decide : ¬ (domain true).mem 0x225b48)
      (h.right ▸ hd.1)) (Core.Run.ofN vb)
    rw [ea,eb]; exact ⟨h,eq⟩
  · obtain ⟨next,nextCut⟩ := post
    exact simulate casesOk ok entry (pl.trans pu) (pr.trans pv) nextCut ua (Core.Run.ofN vb)
termination_by n
decreasing_by exact less (active cut)

def Goal (P : Plan) :=
  Rel.PartialEquivWithScratch rust (domain false) 0x225850 packed (domain true) 0x225850
    (Pre P) obs P.io P.work

theorem goal_of_obligations {P : Plan} (ok : ∀ phase, Obligation P phase) : Goal P := by
  refine ⟨fun _ _ _ h => h.2.2,?_⟩
  rintro s a b ⟨pc,entry,h⟩ hl hr
  change Rel.Run packed (domain true) (s.setPC 0x225850) b at hr
  rw [← pc] at hr
  obtain ⟨_,run⟩ := Core.Run.toN hl
  exact (simulate ok h entry (.refl _) (.refl _) (.init ⟨pc,pc,entry.live,entry.live⟩) run hr).2

#print axioms goal_of_obligations
end London.Query
