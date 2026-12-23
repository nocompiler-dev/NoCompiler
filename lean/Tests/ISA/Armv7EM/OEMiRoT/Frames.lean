import Tests.ISA.Armv7EM.OEMiRoT.Fixed
import Tests.ISA.Armv7EM.OEMiRoT.Platform
import Tests.ISA.Armv7EM.OEMiRoT.Aliases
import Tests.ISA.Armv7EM.OEMiRoT.Stack

/-! Pair calls with returns by checking all incoming edges of each frame.
An outer frame stays live across the entire nested context_boot_go. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

def Layout.live (l : Layout) (pc : Nat) : Bool :=
  if l.entry == 0x0c00837c then
    (0x0c008380 ≤ pc && pc < 0x0c008412) || (0x0c007a68 ≤ pc && pc < 0x0c00836c)
  else l.entry.toNat < pc && pc ≤ l.exitPC.toNat

def Layout.edge (l : Layout) (src dst : Nat) : Bool :=
  (dst != l.entry.toNat || src == l.callPC.toNat) &&
    (!l.live dst || src == l.entry.toNat || l.live src)

/-- Bytes below the SP immediately after the layout's PUSH.
The nested frame adds 36 bytes of saved registers and 404 bytes of locals. -/
def Layout.depth (l : Layout) (pc : Nat) : Word32 :=
  if pc == l.exitPC.toNat then 0
  else if l.entry == 0x0c0007e0 then
    if pc == 0x0c0007e2 then 0 else 36
  else
    let inner : Word32 := if pc == 0x0c008368 || pc ≤ 0x0c007a6e then 0 else 404
    if l.entry == 0x0c007a68 then inner
    else if pc == 0x0c008380 || pc == 0x0c008382 then 0
    else if 0x0c007a68 < pc && pc < 0x0c00836c then 76 + inner
    else 40

def Layout.baseAt (l : Layout) (s : State) := s.regs 13 + l.depth s.pc.toNat

def effect (c : Code) (pc : Addr32) : Mode → Option Word32
  | .platform _ => some 0
  | _ => (c.instr pc).bind delta

def loaderSP (z : Decisions) : Word32 := initialSP - (if early z then 304 else 256) - 8

def endSP (z : Decisions) (pc : Nat) : Option Word32 :=
  if 0x0c00040c ≤ pc && pc ≤ loader then
    some (if pc == 0x0c00040c then loaderSP z + 8 else loaderSP z)
  else if 0x0c000518 ≤ pc && pc ≤ 0x0c000686 then
    some (initialSP - (if pc == 0x0c000518 then 256 else if pc == 0x0c00051a then 264 else 352))
  else none

def Routed (z : Decisions) (s : State) :=
  allowed z s.pc.toNat = true ∧ ∀ v, endSP z s.pc.toNat = some v → s.regs 13 = v

def follows (z : Decisions) (pc : Addr32) (i : Option Instr) (change : Option Word32) (dst : Nat) :=
  !(allowed z pc.toNat && feasible z pc i dst) ||
    (allowed z dst && (endSP z dst).all fun target =>
      ((endSP z pc.toNat).or (spAt pc.toNat)).any fun src => change == some (target - src))

def routeEdge (c : Code) (pc : Addr32) (dst : Nat) :=
  let i := c.instr pc
  let change := effect c pc (mode c pc)
  (gate pc.toNat == none || mode c pc == .single) &&
    (List.range 128).all (fun j => follows (BitVec.ofNat 7 j) pc i change dst)

def stackEdge (c : Code) (pc : Addr32) (dst : Nat) : Bool :=
  if dst == 0x0c0002f6 then true
  else (spAt dst).all fun target => (spAt pc.toNat).any fun src =>
    effect c pc (mode c pc) == some (target - src)

def Layout.balance (l : Layout) (c : Code) (src dst : Nat) : Bool :=
  let pc := BitVec.ofNat 32 src
  !l.live dst || (if src == l.entry.toNat then l.depth dst == 0
    else effect c pc (mode c pc) == some (l.depth src - l.depth dst))

/-- Write region relative to SP. Unknown base registers remain runtime obligations. -/
def stackWrite : Instr → Option Region32
  | .str size _ rn (.off v) _ =>
    if rn == 13 then some ⟨BitVec.ofInt 32 v,size.bytes⟩ else none
  | .strd _ _ rn (.off v) =>
    if rn == 13 then some ⟨BitVec.ofInt 32 v,8⟩ else none
  | .push mask _ =>
    let n := 4 * popcount16 mask
    some ⟨-BitVec.ofNat 32 n,n⟩
  | _ => none

def knownWrite (pc : Nat) (i : Instr) : Option Region32 :=
  match storeAt pc with
  | some a => some ⟨a.offset,a.size⟩
  | none => (stackWrite i).or (fixedStore pc i)

def Layout.separate (l : Layout) (c : Code) (src : Nat) : Bool :=
  ((c.instr (BitVec.ofNat 32 src)).bind (knownWrite src)).all fun r =>
    (List.range 4).all fun j =>
      r.size ≤ (l.depth src + BitVec.ofNat 32 (4*l.saved.length) + BitVec.ofNat 32 j - r.base).toNat

def frameCheck (elf : Image) (c : Code) (pc : Nat) : Bool :=
  match flow elf pc with
  | .edges xs => ready c (BitVec.ofNat 32 pc) && storeOK c (BitVec.ofNat 32 pc) && xs.all fun dst =>
    controlOK c (BitVec.ofNat 32 pc) dst && aliasEdge c (BitVec.ofNat 32 pc) dst &&
      (anchorEdge c (BitVec.ofNat 32 pc) dst && stackEdge c (BitVec.ofNat 32 pc) dst &&
        routeEdge c (BitVec.ofNat 32 pc) dst) && layouts.all fun l =>
      l.edge pc dst && (l.balance c pc dst && (!l.live pc || l.separate c pc))
  | _ => true

private theorem step_effect {c : Code} {P : Perm32} {s t : State} {k : Word32}
    (step : Step .base c P s t) (ok : (c.instr s.pc).bind delta = some k)
    (clear : ∀ i, c.instr s.pc = some i → steady i = false → s.itState = 0) :
    t.regs 13 = s.regs 13 + k := by
  cases step with
  | @exec i _ hi _ he =>
    rw [hi] at ok
    exact delta_sound ok (clear i hi) he

private theorem segment_effect {c : Code} {P : Perm32} {s t : State} {k : Word32}
    {p : PublicData} {m : Mode} (run : Segment c P s t m)
    (localData : Local p m s t) (ok : effect c s.pc m = some k)
    (clear : ∀ i, c.instr s.pc = some i → steady i = false → s.itState = 0) :
    t.regs 13 = s.regs 13 + k := by
  cases run with
  | single step _ | restore step _ _ _ => exact step_effect step ok clear
  | helper step _ ret =>
    exact Eq.trans (ret.sound.preserved Reg4.sp (by decide) (by decide)) (step_effect step ok clear)
  | platform =>
    simp [effect] at ok
    subst k
    rw [BitVec.add_zero]
    exact localData.platform _ rfl Reg4.sp (by decide)

theorem Routed.advance {s t : State} {c : Code} {P : Perm32} {p : PublicData}
    (prior : Routed p.z s) (abs : StackAt s) (it : s.itState = expectedIT s.pc.toNat)
    (rd : ready c s.pc = true) (run : Segment c P s t (mode c s.pc))
    (ctx : Local p (mode c s.pc) s t) (edge : routeEdge c s.pc t.pc.toNat = true) :
    Routed p.z t := by
  simp only [routeEdge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at edge
  have h := edge.2 p.z.toNat p.z.isLt
  have feas := feasible_step ctx.source.branch run edge.1
  simp [follows,prior.1,feas] at h
  refine ⟨h.1,?_⟩
  intro v hv
  have bound := h.2
  have eq : effect c s.pc (mode c s.pc) = some (v - s.regs 13) := by
    cases hu : endSP p.z s.pc.toNat with
    | some src => rw [prior.2 src hu]; simpa [hv,hu] using bound
    | none =>
      cases hs : spAt s.pc.toNat with
      | none => simp [hv,hu,hs] at bound
      | some src => rw [abs src hs]; simpa [hv,hu,hs] using bound
  have change := segment_effect run ctx eq (by
    intro i hi bad
    apply Classical.byContradiction
    intro ne
    exact Bool.noConfusion (bad.symm.trans ((ready_clear it rd ne).2 i hi).1))
  rw [change]
  bv_omega

theorem StackAt.advance {s t : State} {c : Code} {P : Perm32} {p : PublicData}
    (prior : StackAt s) (fixed : Fixed t) (it : s.itState = expectedIT s.pc.toNat)
    (rd : ready c s.pc = true) (run : Segment c P s t (mode c s.pc))
    (ctx : Local p (mode c s.pc) s t) (edge : stackEdge c s.pc t.pc.toNat = true) :
    StackAt t := by
  intro target ht
  by_cases h : t.pc.toNat = 0x0c0002f6
  · rw [h,show spAt 0x0c0002f6 = some initialSP by decide] at ht
    cases ht
    exact (fixed .initial (by rw [h]; decide)).1
  cases hs : spAt s.pc.toNat with
  | none => simp [stackEdge,h,ht,hs] at edge
  | some src =>
    simp [stackEdge,h,ht,hs] at edge
    have change := segment_effect run ctx edge (by
      intro i hi bad
      apply Classical.byContradiction
      intro ne
      exact Bool.noConfusion (bad.symm.trans ((ready_clear it rd ne).2 i hi).1))
    rw [change,prior src hs]
    bv_omega

/-- Derive the memory frame from the instruction's access, including IT skips. -/
def writes : Access → List Region32
  | .wr a n => [⟨a,n⟩]
  | _ => []

def Avoids (c : Code) (s t : State) (slot : Addr32) : Mode → Prop
  | .single | .restore _ => ∀ i, c.instr s.pc = some i →
      ∀ r ∈ writes (access .base i s), ∀ j : Nat, j < 4 → ¬ r.mem (slot + BitVec.ofNat 32 j)
  | .helper | .platform _ => read32 t.mem slot = read32 s.mem slot

private theorem relative_write {i : Instr} {s : State} {w r : Region32}
    (static : stackWrite i = some w) (hr : r ∈ writes (access .base i s)) :
    r.base = s.regs 13 + w.base ∧ r.size = w.size := by
  unfold stackWrite at static
  split at static
  all_goals try contradiction
  all_goals
    simp at static
    first | obtain ⟨rfl,rfl⟩ := static | subst w
    simp [access,Profile.allowsFeature,Instr.feature,Instr.isBranch] at hr
    split at hr <;> simp [writes,evalAddrMode,evalDualMode] at hr
    subst r
    simp [State.reg,Reg4.sp,Reg4.pc,BitVec.sub_eq_add_neg]

private theorem known_relative {i : Instr} {s : State} {w r : Region32} {c : Code}
    (fixed : Fixed s) (stack : StackAt s) (facts : Aliases s) (ok : storeOK c s.pc = true) (hi : c.instr s.pc = some i)
    (static : knownWrite s.pc.toNat i = some w) (hr : r ∈ writes (access .base i s)) :
    r.base = s.regs 13 + w.base ∧ r.size = w.size := by
  unfold knownWrite at static
  cases h : storeAt s.pc.toNat with
  | none =>
    rw [h] at static
    cases hw : stackWrite i with
    | some x =>
      simp [hw] at static
      subst w
      exact relative_write hw hr
    | none =>
      simp [hw] at static
      have hiw := static
      unfold fixedStore at hiw
      split at hiw
      · have bound := fixedStore.sound fixed stack static
        simp [access,Profile.allowsFeature,Instr.feature,Instr.isBranch] at hr
        split at hr <;> simp [writes,evalAddrMode] at hr
        subst r
        exact bound
      · contradiction
  | some a =>
    have mem : a ∈ aliases s.pc.toNat := by
      unfold storeAt at h
      exact List.mem_of_find?_eq_some h
    have eq := facts a mem
    unfold Alias.holds at eq
    simp [storeOK,h,hi] at ok
    subst i
    simp [h] at static
    subst w
    have npc : a.reg ≠ Reg4.pc := by
      have valid : ∀ a ∈ ranges, a.reg ≠ Reg4.pc := by decide
      unfold aliases at mem
      split at mem
      · exact False.elim (List.not_mem_nil mem)
      exact valid a (List.mem_filter.mp mem).1
    cases src : a.source <;>
      simp [Alias.operation,src,access,Profile.allowsFeature,Instr.feature,Instr.isBranch] at hr
    all_goals
      split at hr <;> simp [writes,evalAddrMode] at hr
      subst r
      simp [State.reg,npc,eq,Alias.size,src,MemWidth.bytes]
      <;> decide

def Dynamic (c : Code) (s t : State) (slot : Addr32) : Mode → Prop
  | .single | .restore _ => ∀ i, c.instr s.pc = some i → knownWrite s.pc.toNat i = none →
      ∀ r ∈ writes (access .base i s), ∀ j : Nat, j < 4 → ¬ r.mem (slot + BitVec.ofNat 32 j)
  | .helper | .platform _ => read32 t.mem slot = read32 s.mem slot

private theorem cancelSP (x y z a b : Word32) : x + y + z + a - (x + b) = y + z + a - b := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm _ (x + b), BitVec.add_assoc x b,
    BitVec.add_comm b, BitVec.sub_add_cancel, BitVec.add_assoc x y, BitVec.add_assoc x]

theorem Layout.avoids {c : Code} {s t : State} {l : Layout} {m : Mode}
    (fixed : Fixed s) (abs : StackAt s) (facts : Aliases s) (store : storeOK c s.pc = true)
    (ok : l.separate c s.pc.toNat = true)
    (dyn : Dynamic c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) m) :
    Avoids c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) m := by
  cases m with
  | helper | platform => exact dyn
  | single | restore =>
    intro i hi r hr j hj
    cases hw : knownWrite s.pc.toNat i with
    | none => exact dyn i hi hw r hr j hj
    | some w =>
      obtain ⟨base,size⟩ := known_relative fixed abs facts store hi hw hr
      simp [separate, hi, hw,
        List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
      unfold Machine.Region.mem Layout.baseAt
      rw [base,size]
      rw [cancelSP]
      apply Nat.not_lt.mpr
      simpa using ok j hj

private theorem avoids_step {c : Code} {P : Perm32} {s t : State} {slot : Addr32}
    (step : Step .base c P s t) (h : Avoids c s t slot .single) :
    read32 t.mem slot = read32 s.mem slot := by
  cases step with
  | @exec i live hi ok he =>
    let Q : Perm32 := ⟨P.rd ++ P.wr, writes (access .base i s)⟩
    have perm : InstrOk .base Q i s := by
      unfold InstrOk at ok ⊢
      cases ha : access .base i s <;> rw [ha] at ok
      · exact ok
      · trivial
      · intro j hj
        obtain ⟨r,hr,hm⟩ := ok j hj
        exact ⟨r,List.mem_append.mpr (.inl hr),hm⟩
      · rename_i a n
        intro j hj
        refine ⟨⟨a,n⟩,by simp [Q,ha,writes],?_⟩
        simp only [Machine.Region.mem, show a + BitVec.ofNat 32 j - a = BitVec.ofNat 32 j by bv_omega, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
    have small : Step .base c Q s t := .exec live hi perm he
    refine congrArg (BitVec.ofNat 32) (readLE_congr fun j hj => small.frame _ ?_)
    rintro ⟨r,hr,hm⟩
    exact h i hi r hr j hj hm

theorem Avoids.word {c : Code} {P : Perm32} {s t : State} {slot : Addr32} {m : Mode}
    (h : Avoids c s t slot m) (run : Segment c P s t m) :
    read32 t.mem slot = read32 s.mem slot := by
  cases run with
  | single step _ | restore step _ _ _ => exact avoids_step step h
  | helper | platform => exact h

/-- Only unresolved writes and summarized segments need runtime evidence. -/
structure Discipline (c : Code) (s t : State) : Prop where
  keep : ∀ l ∈ layouts, l.live s.pc.toNat → l.live t.pc.toNat →
    Dynamic c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) (mode c s.pc)

inductive Dispatch (c : Code) (P : Perm32) (s t : State) : Prop
  | single (kind : mode c s.pc = .single) (step : Step .base c P s t)
  | helper {u} (kind : mode c s.pc = .helper) (step : Step .base c P s u)
      (ret : Body c P u t)
  | platform {n} (kind : mode c s.pc = .platform n) (step : PlatformStep c P s t n)
  | pop (l : Layout) (member : l ∈ layouts) (atExit : s.pc = l.exitPC)
      (step : Step .base c P s t)

structure Runtime (c : Code) (p : PublicData) (s t : State) : Prop where
  source : Sources p s
  slot : mode c s.pc = .helper → Fact.slot ∈ need t.pc.toNat →
    read32 t.mem vectorSlot = read32 s.mem vectorSlot
  keep : (∀ n, mode c s.pc ≠ .platform n) →
    ∀ l ∈ layouts, l.live s.pc.toNat → l.live t.pc.toNat →
      Dynamic c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) (mode c s.pc)

private theorem db_link {s : State} (facts : Aliases s) (pc : s.pc = 0x0c0083e6)
    {l : Layout} (hl : l ∈ layouts) (live : l.live s.pc.toNat = true) :
    read32 (dbNext s).mem (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) =
      read32 s.mem (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) := by
  have addr : s.regs 3 = s.regs 13 + 40#32 :=
    facts ⟨0x83e4,0x83e6,3,40,none⟩ (by rw [pc]; decide +kernel)
  have off : ∀ l ∈ layouts, l.live 0x0c0083e6 = true →
      l.depth 0x0c0083e6 + BitVec.ofNat 32 (4*l.saved.length) = 60#32 := by decide
  rw [pc] at live
  unfold Layout.baseAt
  rw [pc,BitVec.add_assoc,show (0x0c0083e6 : Addr32).toNat = 0x0c0083e6 by decide,off l hl live]
  exact db_preserve addr

theorem Dispatch.contracts {c : Code} {P : Perm32} {s t : State} {p : PublicData}
    (run : Dispatch c P s t) (env : Runtime c p s t)
    (it : s.itState = expectedIT s.pc.toNat) (facts : Aliases s)
    (calls : layouts.all (·.check c) = true) :
    Discipline c s t ∧ Boundary p (mode c s.pc) s t := by
  by_cases other : ∀ n, mode c s.pc ≠ .platform n
  · refine ⟨⟨env.keep other⟩,env.source,?_,?_,?_,?_⟩
    · exact fun n h => False.elim (other n h)
    · rintro (h|⟨n,h⟩)
      · exact env.slot h
      · exact False.elim (other n h)
    · exact fun n h => False.elim (other n h)
    · exact fun n h => False.elim (other n h)
  cases run with
  | single kind _ | helper kind _ _ => simp [kind] at other
  | pop l hl pc _ =>
    have check := List.all_eq_true.mp calls l hl
    simp only [Layout.check, Bool.and_eq_true, beq_iff_eq] at check
    simp [pc,check.1.1.1.1.2] at other
  | platform kind step =>
    rw [kind]
    refine ⟨⟨?_⟩,step.boundary it env.source⟩
    intro l hl live _
    rw [kind]
    cases step with
    | system => rfl
    | stmdb _ _ pc =>
      rcases pc with pc|pc
      · have none : ∀ l ∈ layouts, l.live 0x0c000580 = false := by decide
        rw [pc,show (0x0c000580 : Addr32).toNat = 0x0c000580 by decide,none l hl] at live
        exact False.elim (Bool.noConfusion live)
      · exact db_link facts pc hl live

inductive Prefix (elf : Image) (P : Perm32) (p : PublicData) (start : State) :
    State → Prop
  | resetPC (it : start.itState = 0) (pc : start.pc.toNat = reset) : Prefix elf P p start start
  | more {s t xs} (prev : Prefix elf P p start s)
      (active : flow elf s.pc.toNat = .edges xs)
      (step : Dispatch (linked elf) P s t)
      (env : Runtime (linked elf) p s t) : Prefix elf P p start t

structure Origin (c : Code) (P : Perm32) (s : State) : Prop where
  entered : ∀ l ∈ layouts, s.pc = l.entry →
    ∃ a : State, a.pc = l.callPC ∧ a.itState = 0 ∧ Step .base c P a s
  pushed : ∀ l ∈ layouts, l.live s.pc.toNat →
    ∃ a u v : State, a.pc = l.callPC ∧ a.itState = 0 ∧ Step .base c P a u ∧
      Step .base c P u v ∧ l.baseAt s = v.reg Reg4.sp ∧ read32 s.mem (l.slot v) = read32 v.mem (l.slot v)

private theorem singleStep {c : Code} {P : Perm32} {s t : State}
    (run : Segment c P s t (mode c s.pc)) (h : mode c s.pc = .single) :
    Step .base c P s t := by
  rw [h] at run
  cases run with | single step _ => exact step

theorem Origin.advance {c : Code} {P : Perm32} {s t : State}
    (calls : layouts.all (·.check c) = true)
    (o : Origin c P s) (run : Segment c P s t (mode c s.pc))
    (stack : Discipline c s t) (it : s.itState = expectedIT s.pc.toNat)
    (rd : ready c s.pc = true) (fixed : Fixed s) (abs : StackAt s) (facts : Aliases s) (store : storeOK c s.pc = true)
    {p : PublicData} (localData : Local p (mode c s.pc) s t)
    (cert : ∀ l ∈ layouts, (l.edge s.pc.toNat t.pc.toNat &&
      (l.balance c s.pc.toNat t.pc.toNat && (!l.live s.pc.toNat || l.separate c s.pc.toNat))) = true) :
    Origin c P t := by
  have modes : ∀ l ∈ layouts, mode c l.callPC = .single ∧ mode c l.entry = .single := by
    intro l hl
    have h := List.all_eq_true.mp calls l hl
    simp only [Layout.check, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  simp only [Bool.and_eq_true] at cert
  have edges := fun l hl => (cert l hl).1
  simp only [Layout.edge, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, Bool.not_eq_true', BitVec.toNat_inj] at edges
  constructor
  · intro l hl pc
    have src := (edges l hl).1.resolve_left (fun ne => ne (congrArg BitVec.toNat pc))
    have zero : ∀ l ∈ layouts, expectedIT l.callPC.toNat = 0 := by decide
    exact ⟨s,src,by rw [it,src,zero l hl],singleStep run (by rw [src]; exact (modes l hl).1)⟩
  · intro l hl live
    have balance := (cert l hl).2.1
    simp only [Layout.balance, live, Bool.not_true, Bool.false_or, BitVec.ofNat_toNat,
      beq_iff_eq, BitVec.toNat_inj] at balance
    by_cases src : s.pc = l.entry
    · obtain ⟨a,pc,it,call⟩ := o.entered l hl src
      exact ⟨a,s,t,pc,it,call,singleStep run (by rw [src]; exact (modes l hl).2),
        by simp [Layout.baseAt, show l.depth t.pc.toNat = 0 by simpa [src] using balance,
          State.reg, Reg4.sp, Reg4.pc],rfl⟩
    · have prior := (edges l hl).2.resolve_left (by simp [src, live])
      obtain ⟨a,u,v,pc,hit,call,push,base,word⟩ := o.pushed l hl prior
      have protect := Layout.avoids (l := l) fixed abs facts store (by simpa [prior] using (cert l hl).2.2)
        (stack.keep l hl prior live)
      simp only [src, ↓reduceIte, beq_iff_eq] at balance
      have sp := segment_effect run localData balance (by
        intro i hi hs
        apply Classical.byContradiction
        intro ne
        exact Bool.noConfusion (hs.symm.trans ((ready_clear it rd ne).2 i hi).1))
      have eq : l.baseAt t = l.baseAt s := by
        unfold Layout.baseAt
        rw [sp]
        bv_omega
      refine ⟨a,u,v,pc,hit,call,push,eq.trans base,Eq.trans ?_ word⟩
      rw [base] at protect
      exact protect.word run

theorem Prefix.sound {elf : Image} {P : Perm32} {p : PublicData} {start t : State}
    {pcs : List Nat} (ok : certified elf pcs = true)
    (calls : layouts.all (·.check (linked elf)) = true)
    (edges : pcs.all (frameCheck elf (linked elf)) = true)
    (safe : ProtectsPool P) (init : LoadedPool elf start) (run : Prefix elf P p start t) :
    History elf P p start t ∧ t.itState = expectedIT t.pc.toNat ∧ (t.pc.toNat ≠ reset → t.halted = false) ∧
      Routed p.z t ∧ Fixed t ∧ StackAt t ∧ Aliases t ∧ Origin (linked elf) P t := by
  induction run with
  | resetPC it pc =>
    refine ⟨.beginBoot pc, by rw [it,pc]; decide, fun h => False.elim (h pc), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Routed
      rw [pc]
      exact ⟨rfl, fun _ h => by cases h⟩
    · intro a ha
      rw [pc,show anchor reset = none by decide] at ha
      cases ha
    · intro v hv
      rw [pc,show spAt reset = none by decide] at hv
      cases hv
    · intro a ha
      rw [pc, show aliases reset = [] by decide] at ha
      exact False.elim (List.not_mem_nil ha)
    · intro l hl he
      have h : ∀ l ∈ layouts, reset ≠ l.entry.toNat := by decide
      exact False.elim (h l hl (pc.symm.trans (congrArg BitVec.toNat he)))
    · intro l hl
      rw [pc]
      have h : ∀ l ∈ layouts, l.live reset = false := by decide
      simp [h l hl]
  | @more s t xs _ active step env ih =>
    obtain ⟨hist,it,_,routed,fixed,abs,facts,o⟩ := ih
    obtain ⟨stack,localData⟩ := step.contracts env it facts calls
    obtain ⟨_,mem,loaded⟩ := hist.trace.sound ok safe init
    have edge := List.all_eq_true.mp edges _ mem
    simp only [frameCheck, active, List.all_eq_true, Bool.and_eq_true, BitVec.ofNat_toNat] at edge
    have rd := edge.1.1
    have seg : Segment (linked elf) P s t (mode (linked elf) s.pc) := by
      cases step with
      | single kind step =>
        rw [kind]
        refine .single step ?_
        intro i hi branch
        by_cases clear : s.itState = 0
        · exact noIT clear
        exact False.elim (Bool.noConfusion (branch.symm.trans ((ready_clear it rd clear).2 i hi).2))
      | helper kind step ret =>
        rw [kind]
        refine .helper step ?_ ret
        apply Classical.byContradiction
        intro ne
        have h := (ready_clear it rd ne).1
        simp [kind] at h
      | platform kind run =>
        rw [kind]
        exact run.segment
      | pop l hl pc pop =>
        have zeroIT : ∀ l ∈ layouts, expectedIT l.exitPC.toNat = 0 := by decide
        have clear : s.itState = 0 := by rw [it,pc,zeroIT l hl]
        have live : ∀ l ∈ layouts, l.live l.exitPC.toNat = true := by decide
        obtain ⟨a,u,v,ha,it,call,push,base,word⟩ := o.pushed l hl (pc.symm ▸ live l hl)
        have zero : ∀ l ∈ layouts, l.depth l.exitPC.toNat = 0 := by decide
        have sp : s.reg Reg4.sp = l.baseAt s := by
          simp [Layout.baseAt, pc, zero l hl, State.reg, Reg4.sp, Reg4.pc]
        exact Layout.restore (List.all_eq_true.mp calls l hl) ha it call push
          (sp.trans base) word pc clear pop
    simp only [certified, Bool.and_eq_true, List.all_eq_true] at ok
    have check := ok.2 _ mem
    simp only [checkPC, BitVec.ofNat_toNat, active, Bool.and_eq_true, beq_iff_eq] at check
    have dst := edge.2 _ (seg.sound check.2)
    obtain ⟨ctx,out⟩ := Boundary.advance it localData seg dst.1.1.1
    have target := fixed.advance it loaded ok.1.2 seg dst.1.2.1.1
    exact ⟨.next hist active seg ctx,out,fun _ => localData.running seg,
      routed.advance abs it rd seg ctx dst.1.2.2,target,
      abs.advance target it rd seg ctx dst.1.2.1.2,facts.advance it seg dst.1.1.2,
      o.advance calls seg stack it rd fixed abs facts edge.1.2 ctx
      (by simpa only [Bool.and_eq_true] using dst.2)⟩

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
