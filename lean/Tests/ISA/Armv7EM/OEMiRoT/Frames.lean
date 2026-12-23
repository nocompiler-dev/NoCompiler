import Tests.ISA.Armv7EM.OEMiRoT.StackEffect
import Tests.ISA.Armv7EM.OEMiRoT.Stack
import Tests.ISA.Armv7EM.OEMiRoT.Provenance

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

def Layout.separate (l : Layout) (c : Code) (src : Nat) : Bool :=
  ((c.instr (BitVec.ofNat 32 src)).bind stackWrite).all fun r =>
    (List.range 4).all fun j =>
      r.size ≤ (l.depth src + BitVec.ofNat 32 (4*l.saved.length) + BitVec.ofNat 32 j - r.base).toNat

def frameCheck (elf : Image) (c : Code) (pc : Nat) : Bool :=
  match flow elf pc with
  | .edges xs => xs.all fun dst => layouts.all fun l =>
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

def Dynamic (c : Code) (s t : State) (slot : Addr32) : Mode → Prop
  | .single | .restore _ => ∀ i, c.instr s.pc = some i → stackWrite i = none →
      ∀ r ∈ writes (access .base i s), ∀ j : Nat, j < 4 → ¬ r.mem (slot + BitVec.ofNat 32 j)
  | .helper | .platform _ => read32 t.mem slot = read32 s.mem slot

private theorem cancelSP (x y z a b : Word32) : x + y + z + a - (x + b) = y + z + a - b := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm _ (x + b), BitVec.add_assoc x b,
    BitVec.add_comm b, BitVec.sub_add_cancel, BitVec.add_assoc x y, BitVec.add_assoc x]

theorem Layout.avoids {c : Code} {s t : State} {l : Layout} {m : Mode}
    (ok : l.separate c s.pc.toNat = true)
    (dyn : Dynamic c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) m) :
    Avoids c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) m := by
  cases m with
  | helper | platform => exact dyn
  | single | restore =>
    intro i hi r hr j hj
    cases hw : stackWrite i with
    | none => exact dyn i hi hw r hr j hj
    | some w =>
      obtain ⟨base,size⟩ := relative_write (s := s) (r := r) (i := i) hw hr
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

/-- Conditional execution of a stack adjustment requires a separate proof.
No saved SP or return address is supplied by the trace. -/
structure Discipline (c : Code) (s t : State) : Prop where
  enter : ∀ l ∈ layouts, s.pc = l.callPC → s.itState = 0
  adjust : ∀ l ∈ layouts, l.live s.pc.toNat → l.live t.pc.toNat →
    ∀ i, c.instr s.pc = some i → steady i = false → s.itState = 0
  keep : ∀ l ∈ layouts, l.live s.pc.toNat → l.live t.pc.toNat →
    Dynamic c s t (l.baseAt s + BitVec.ofNat 32 (4*l.saved.length)) (mode c s.pc)

inductive Dispatch (c : Code) (P : Perm32) (s t : State) : Prop
  | ordinary (run : Segment c P s t (mode c s.pc))
      (other : ∀ lr, mode c s.pc ≠ .restore lr)
  | pop (l : Layout) (member : l ∈ layouts) (atExit : s.pc = l.exitPC)
      (clear : s.itState = 0) (step : Step .base c P s t)

inductive Prefix (elf : Image) (P : Perm32) (p : PublicData) (start : State) :
    State → Prop
  | resetPC (pc : start.pc.toNat = reset) : Prefix elf P p start start
  | more {s t xs} (prev : Prefix elf P p start s)
      (active : flow elf s.pc.toNat = .edges xs)
      (step : Dispatch (linked elf) P s t)
      (stack : Discipline (linked elf) s t)
      (localData : Local p (mode (linked elf) s.pc) s t) : Prefix elf P p start t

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
    (stack : Discipline c s t)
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
    exact ⟨s,src,stack.enter l hl src,singleStep run (by rw [src]; exact (modes l hl).1)⟩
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
      obtain ⟨a,u,v,pc,it,call,push,base,word⟩ := o.pushed l hl prior
      have protect := Layout.avoids (l := l) (by simpa [prior] using (cert l hl).2.2)
        (stack.keep l hl prior live)
      simp only [src, ↓reduceIte, beq_iff_eq] at balance
      have sp := segment_effect run localData balance (stack.adjust l hl prior live)
      have eq : l.baseAt t = l.baseAt s := by
        unfold Layout.baseAt
        rw [sp]
        bv_omega
      refine ⟨a,u,v,pc,it,call,push,eq.trans base,Eq.trans ?_ word⟩
      rw [base] at protect
      exact protect.word run

theorem Prefix.sound {elf : Image} {P : Perm32} {p : PublicData} {start t : State}
    {pcs : List Nat} (ok : certified elf pcs = true)
    (calls : layouts.all (·.check (linked elf)) = true)
    (edges : pcs.all (frameCheck elf (linked elf)) = true)
    (safe : ProtectsPool P) (init : LoadedPool elf start) (run : Prefix elf P p start t) :
    History elf P p start t ∧ Origin (linked elf) P t := by
  induction run with
  | resetPC pc =>
    refine ⟨.beginBoot pc, ?_, ?_⟩
    · intro l hl he
      have h : ∀ l ∈ layouts, reset ≠ l.entry.toNat := by decide
      exact False.elim (h l hl (pc.symm.trans (congrArg BitVec.toNat he)))
    · intro l hl
      rw [pc]
      have h : ∀ l ∈ layouts, l.live reset = false := by decide
      simp [h l hl]
  | @more s t xs _ active step stack localData ih =>
    obtain ⟨hist,o⟩ := ih
    have seg : Segment (linked elf) P s t (mode (linked elf) s.pc) := by
      cases step with
      | ordinary run _ => exact run
      | pop l hl pc clear pop =>
        have live : ∀ l ∈ layouts, l.live l.exitPC.toNat = true := by decide
        obtain ⟨a,u,v,ha,it,call,push,base,word⟩ := o.pushed l hl (pc.symm ▸ live l hl)
        have zero : ∀ l ∈ layouts, l.depth l.exitPC.toNat = 0 := by decide
        have sp : s.reg Reg4.sp = l.baseAt s := by
          simp [Layout.baseAt, pc, zero l hl, State.reg, Reg4.sp, Reg4.pc]
        exact Layout.restore (List.all_eq_true.mp calls l hl) ha it call push
          (sp.trans base) word pc clear pop
    have mem := (hist.trace.sound ok safe init).2.1
    simp only [certified, Bool.and_eq_true, List.all_eq_true] at ok
    have check := ok.2 _ mem
    simp only [checkPC, BitVec.ofNat_toNat, active, Bool.and_eq_true, beq_iff_eq] at check
    have edge := List.all_eq_true.mp edges _ mem
    simp only [frameCheck, active, List.all_eq_true] at edge
    exact ⟨.next hist active seg localData, o.advance calls seg stack localData (edge _ (seg.sound check.2))⟩

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
