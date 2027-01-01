import QueryInit
namespace London.Query.Output
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 2000000

abbrev K := BitVec 5
abbrev get (s : State) (i : K) := s.regs.read i
abbrev write (s : State) (i : K) (v : W) := s.writeReg64 (.gpr i) v

-- Only live scratch registers are related. x12 is local to the two
-- different predecessor addressing modes.
def live (p : W) (k : K) : Bool :=
  decide (15 ≤ k) ||
  (k == 1 && decide (0x225a9c ≤ p)) ||
  (k == 8 && decide (0x225aa0 ≤ p)) ||
  (k == 9 && decide (0x225a98 ≤ p) && (decide (p ≤ 0x225aac) ||
    decide (0x225acc ≤ p ∧ p ≤ 0x225b08) || decide (0x225b1c ≤ p))) ||
  (k == 10 && decide (0x225ad0 ≤ p ∧ p ≤ 0x225b08)) ||
  (k == 11 && decide (0x225abc ≤ p ∧ p ≤ 0x225b08))

def flags (p : W) : Bool :=
  ([0x225a8c,0x225aa4,0x225aac,0x225ac0,0x225ac4,0x225adc,0x225ae0,
    0x225af0,0x225af8,0x225afc,0x225b10,0x225b2c] : List W).contains p

structure MemEq (P : Plan) (s : State) (l r : Memory) : Prop where
  outer : ∀ a, ¬ Rel.ScratchRange.contains P.work s a → l.read8 a = r.read8 a
  records : CSR.Records (P.layout s) l r

structure Sync (P : Plan) (s : State) (pc : W) (l r : State) : Prop where
  pcL : l.pc = pc
  pcR : r.pc = pc
  sp : l.sp = r.sp
  regs : ∀ k, live pc k → get l k = get r k
  ps : flags pc → l.pstate = r.pstate
  memory : MemEq P s l.mem r.mem

def Away (d : CSR.Layout) (p : W) :=
  ∀ k, d.live k → Relax.Apart (d.distance k) p ∧ Relax.Apart (d.parent k) p ∧
    Relax.Apart (d.packed k) p

variable {P : Plan} {s l r u v : State} {pc q : W} {m n : Memory}

theorem MemEq.store (h : MemEq P s m n) {a : W} (z : W) (sep : Away (P.layout s) a) :
    MemEq P s (m.write64 a z) (n.write64 a z) := by
  constructor
  · intro b hb
    simp only [Memory.write64,Adequacy.read8_write8,h.outer b hb]
  · intro k hk
    obtain ⟨d,p,t⟩ := sep k hk
    rw [Relax.preserved _ _ _ _ d,Relax.preserved _ _ _ _ t,Relax.preserved _ _ _ _ p]
    exact h.records k hk

theorem MemEq.load (h : MemEq P s m n) {a : W} (pub : CSR.Disjoint P.work s a) :
    m.read64 a = n.read64 a :=
  CSR.word_eq (fun i hi => h.outer _ (pub i hi))

theorem MemEq.cost (h : MemEq P s m n) {a b : W}
    (whereAt : ∃ k, (P.layout s).live k ∧ a = (P.layout s).distance k ∧
      b = (P.layout s).packed k) : m.read64 a = Tables.low32 n b := by
  obtain ⟨k,hk,rfl,rfl⟩ := whereAt
  exact (h.records k hk).1.trans (Tables.read_parts _ _).1.symm

theorem MemEq.parent (h : MemEq P s m n) {a b : W}
    (whereAt : ∃ k, (P.layout s).live k ∧ a = (P.layout s).parent k ∧
      b = (P.layout s).packed k ∧ m.read64 ((P.layout s).distance k) ≠ 0xffffffff) :
    m.read64 a = Tables.low32 n (b+4) := by
  obtain ⟨k,hk,rfl,rfl,fin⟩ := whereAt
  exact ((h.records k hk).2 fin).trans (Tables.read_parts _ _).2.symm

-- Register and memory transformers used for the straight-line steps.
def Values (P : Plan) (s : State) (mask : K → Bool) (l r : State) :=
  l.sp = r.sp ∧ (∀ k, mask k → get l k = get r k) ∧ MemEq P s l.mem r.mem

variable {mask : K → Bool}
theorem Values.put (h : Values P s mask l r) (i : K) (v w : W) (eq : v = w) (hi : i ≠ 31) :
    Values P s (fun k => k == i || mask k) (write l i v) (write r i w) := by
  subst w
  refine ⟨h.1,?_,h.2.2⟩
  intro k hk
  simp only [Bool.or_eq_true_iff,beq_iff_eq] at hk
  simp only [get,write,State.writeReg64,beq_iff_eq,RegFile.write,RegFile.read]
  split
  · contradiction
  dsimp only
  split
  · rfl
  · exact h.2.1 k (hk.resolve_left (by assumption))

theorem Values.drop (h : Values P s mask l r) (i : K) (v w : W) :
    Values P s (fun k => k != i && mask k) (write l i v) (write r i w) := by
  refine ⟨h.1,?_,h.2.2⟩
  intro k hk
  simp only [Bool.and_eq_true_iff,bne_iff_ne] at hk
  simp only [get,write,State.writeReg64,RegFile.write,RegFile.read]
  split
  · exact h.2.1 k hk.2
  dsimp only
  rw [ite_eq_right hk.1,ite_eq_right hk.1]
  exact h.2.1 k hk.2

theorem Sync.values (h : Sync P s pc l r) : Values P s (live pc) l r :=
  ⟨h.sp,h.regs,h.memory⟩

def includes (pc : W) (mask : K → Bool) : Bool :=
  (List.range 32).all fun n => !(live pc (BitVec.ofNat 5 n)) || mask (BitVec.ofNat 5 n)

theorem Values.next (h : Values P s mask l r) (a b : PState) (pc : W)
    (inc : includes pc mask = true) (ps : flags pc → a = b) :
    Sync P s pc (I l pc a) (I r pc b) := by
  refine ⟨rfl,rfl,h.1,?_,ps,h.2.2⟩
  intro k hk
  have ok := List.all_eq_true.mp inc k.toNat (List.mem_range.mpr k.isLt)
  simp [hk] at ok
  exact h.2.1 k ok

abbrev D := Phase.dom false .result
abbrev StepL := Step rust NoCompiler.Perm.top
abbrev StepR := Step packed NoCompiler.Perm.top
def advance (l : State) (pc : W) (f : PState) := {l with pc, pstate := f}
def normal (l : State) := {l with status := .Running}
theorem Values.store (h : Values P s mask l r) (a b z w : W)
    (addr : a = b) (eq : z = w) (sep : Away (P.layout s) a) :
    Values P s mask (l.setMem (l.mem.write64 a z)) (r.setMem (r.mem.write64 b w)) := by
  subst b; subst w
  exact ⟨h.1,h.2.1,h.2.2.store z sep⟩

def sites : List W := [0x225a84, 0x225a88, 0x225a8c, 0x225a90, 0x225a94, 0x225a98, 0x225a9c, 0x225aa0, 0x225aa4, 0x225aa8, 0x225aac, 0x225ab0, 0x225ab4, 0x225ab8, 0x225abc, 0x225ac0, 0x225ac4, 0x225ac8, 0x225acc, 0x225ad0, 0x225ad4, 0x225ad8, 0x225adc, 0x225ae0, 0x225ae4, 0x225ae8, 0x225aec, 0x225af0, 0x225af4, 0x225af8, 0x225afc, 0x225b00, 0x225b04, 0x225b08, 0x225b0c, 0x225b10, 0x225b14, 0x225b18, 0x225b1c, 0x225b20, 0x225b24, 0x225b28, 0x225b2c, 0x225b30, 0x225b34, 0x225b38, 0x225b3c, 0x225b40, 0x225b44]

def Next (P : Plan) (s u v : State) := ∃ q, (q = 0x225b48 ∨ D.mem q ∧ q ∈ sites) ∧ At q u v ∧ Sync P s q u v

theorem decode {c : Code} {inst : Instr} (st : Step c NoCompiler.Perm.top l u)
    (p : l.pc = pc) (atPC : instrAt c pc = some inst)
    (ok : InstrOk NoCompiler.Perm.top inst l) :
    u = normal (exec inst l) := by
  have res := Step.upstream (by rw [p]; exact atPC) ok st
  rw [res.1]; unfold normal; rw [← res.2.2]

end London.Query.Output
