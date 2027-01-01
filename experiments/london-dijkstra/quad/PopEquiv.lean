import PopEntry
namespace London.Pop
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- Heap size before the pop is N+1. The two memories may differ at every
-- heap slot. model only observes unsigned keys, not their representation.
def model (s : State) : Quad.Mem := fun k => (atKey s s.mem k).toNat

structure Entry (s : State) (N : Nat) : Prop where
  pc : s.pc = 0x22587c
  running : s.status = .Running
  old : (count s).toNat = N+1
  small : N < 2^60
  cap : N+1 < (len s).toNat
  rd : ∀ k, k ≤ N+1 → s.mem.canRead (addr s (w k)) 8 = true
  wr : ∀ k, 1 ≤ k → k ≤ N+1 → s.mem.canWrite (addr s (w k)) 8 = true

variable {s l r : State} {N : Nat}

theorem Entry.sz (h : Entry s N) : size (basis s) = N := by
  change (count s - 1).toNat = N
  have := h.old
  simp [BitVec.toNat_sub]; omega

theorem Entry.last (h : Entry s N) : model s (N+1) = (tail (basis s)).toNat := by
  unfold model atKey
  rw [← h.old]
  have e : w (count s).toNat = count s := by simp [w]
  rw [e]
  rfl

theorem Entry.safe (h : Entry s N) : Safe (basis s) (basis s).mem (model s) := by
  refine ⟨h.sz.symm ▸ h.small,?_,?_,?_,fun k _ => rfl,?_,fun _ _ => rfl⟩
  · rw [h.sz]; exact h.cap
  · rw [h.sz]; exact h.rd
  · rw [h.sz]; exact h.wr
  · rw [h.sz]; exact h.last

theorem Entry.root_read (h : Entry s N) : s.mem.canRead (base s+8) 8 = true :=
  h.rd 1 (by omega)

theorem Entry.tail_read (h : Entry s N) : s.mem.canRead (addr s (count s)) 8 = true := by
  have rd := h.rd (count s).toNat (by rw [h.old]; exact Nat.le_refl _)
  simpa [w] using rd

theorem Entry.start (h : Entry s N) : I s 0x22587c s.pstate = s := by
  unfold I; rw [← h.pc,← h.running]

theorem Entry.bound (h : Entry s N) : count s < len s :=
  BitVec.lt_def.mpr (h.old.symm ▸ h.cap)

theorem binary_path (h : Entry s N) :
    Path (basis s) orig Quad.binary (model s) 1 s := by
  have start : Go orig (I s 0x22587c s.pstate) (I (loaded s) 0x22588c (cmp (count s) (len s))) :=
    enter h.bound h.root_read h.tail_read (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  rw [h.start] at start
  apply back (start.trans decB)
  rw [normalize]
  apply back dispatch
  by_cases few : count s < 3
  · simp only [carry,few,not_true,↓reduceIte]
    apply back (init225898.trans skip)
    apply finishB h.safe (by decide) (by omega)
    intro k c
    simp only [Quad.Child,Quad.binary,h.sz] at c
    have := h.old
    simp [BitVec.lt_def] at few
    omega
  · simp only [carry,few,not_false_eq_true,↓reduceIte]
    apply back (init2258a0.trans init2258a4)
    apply binary_loop h.safe (by decide)
    rw [h.sz]
    have := h.old
    simp [BitVec.lt_def] at few
    omega

theorem quad_path (h : Entry s N) :
    Path (basis s) opt Quad.quad (model s) 1 s := by
  have start : Go opt (I s 0x22587c s.pstate) (I (loaded s) 0x22588c (cmp (count s) (len s))) :=
    enter h.bound h.root_read h.tail_read (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  rw [h.start] at start
  apply back (start.trans decQ)
  rw [normalize]
  apply back init225890
  exact quad_loop h.safe (by decide) (by omega)

def Post (s : State) (N : Nat) (layout : Quad.Layout) (y : State) :=
  ∃ B, Quad.Pop layout N (model s) B ∧ Exit (basis s) B y

theorem total {code : Code} {layout : Quad.Layout} (h : Entry s N)
    (p : Path (basis s) code layout (model s) 1 s) :
    Exec code NoCompiler.Perm.top D (Post s N layout) s := by
  obtain ⟨B,y,down,ex,go⟩ := p
  apply go
  have out : ¬ D.mem 0x225910 := by decide
  have pc : y.pc = 0x225910 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ex
    rfl
  refine .done ⟨fun here => out (pc ▸ here.1 : D.mem 0x225910),B,?_,ex⟩
  unfold Quad.Pop
  rw [h.last,← h.sz]
  exact down

theorem pop_total (hl : Entry l N) (hr : Entry r N) :
    Exec orig NoCompiler.Perm.top D (Post l N Quad.binary) l ∧
    Exec opt NoCompiler.Perm.top D (Post r N Quad.quad) r :=
  ⟨total hl (binary_path hl),total hr (quad_path hr)⟩

#print axioms pop_total

-- Agreement on the live prefix suffices even though the underlying memory
-- functions are total and the two images can have unrelated unused slots.
theorem transfer {A B : Quad.Mem} {layout : Quad.Layout}
    (eq : ∀ k, k ≤ N → A k = B k) (ord : Quad.Ordered layout A N) :
    Quad.Ordered layout B N ∧ ∀ x, Quad.tally A x N = Quad.tally B x N := by
  constructor
  · intro k lo hi
    have p := layout.valid k lo
    rw [← eq k hi,← eq _ (by omega)]
    exact ord k lo hi
  · intro x
    clear ord
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Quad.tally,Quad.tally,ih (fun k hk => eq k (by omega)),eq _ (by omega)]

structure Effect (s y : State) (N : Nat) : Prop where
  pc : y.pc = 0x225910
  running : y.status = .Running
  popped : (y.regs.read 8).toNat = model s 1
  node : y.regs.read 19 = w32 (y.regs.read 8)
  remaining : size y = N
  sp : y.sp = s.sp
  vec : y.vregs = s.vregs
  untouched : ∀ k : BitVec 5, 4 < k → (k < 8 ∨ 14 < k) → k ≠ 19 → k ≠ 21 →
    y.regs.read k = s.regs.read k
  frame : ∀ x : W, (∀ k, 1 ≤ k → k ≤ N+1 → ∀ b : W, b < 8 →
    x ≠ addr s (w k) + b) → y.mem.read8 x = s.mem.read8 x

theorem effect {B : Quad.Mem} {y : State} (h : Entry s N) (ex : Exit (basis s) B y) :
    Effect s y N ∧ ∀ k, k ≤ N → B k = model y k := by
  obtain ⟨f,m,a,j,c,d,e,z,p,q,r,t,safe,rfl⟩ := ex
  refine ⟨⟨rfl,rfl,rfl,rfl,h.sz,rfl,rfl,?_,?_⟩,?_⟩
  · intro k low outside h19 h21
    have ne (x : BitVec 5) (range : x ≤ 4 ∨ (8 ≤ x ∧ x ≤ 14)) : k ≠ x := by
      intro eq; subst x
      simp [BitVec.lt_def,BitVec.le_def] at low outside range
      omega
    have h0 := ne 0 (by decide)
    have h1 := ne 1 (by decide)
    have h2 := ne 2 (by decide)
    have h3 := ne 3 (by decide)
    have h4 := ne 4 (by decide)
    have h8 := ne 8 (by decide)
    have h9 := ne 9 (by decide)
    have h10 := ne 10 (by decide)
    have h11 := ne 11 (by decide)
    have h12 := ne 12 (by decide)
    have h13 := ne 13 (by decide)
    have h14 := ne 14 (by decide)
    simp at h0 h1 h2 h3 h4 h8 h9 h10 h11 h12 h13 h14 h19 h21
    simp [S,basis,loaded,State.writeReg64,RegFile.write,RegFile.read,
      h0,h1,h2,h3,h4,h8,h9,h10,h11,h12,h13,h14,h19,h21]
  · intro x hx
    have p := safe.frame x
    rw [h.sz] at p
    exact p hx
  · intro k hk
    exact (safe.read k (by rw [h.sz]; omega)).symm

structure Agree (l r l' r' : State) (N : Nat) : Prop where
  left : Effect l l' N
  right : Effect r r' N
  key : l'.regs.read 8 = r'.regs.read 8
  node : l'.regs.read 19 = r'.regs.read 19
  heaps : Quad.Same N (model l') (model r')

-- The two actual machine executions enter at the common pre-pop PC. Their
-- heap layouts and tail keys may differ. They leave just before the node check.
theorem pop_equiv {l' r' : State} (hl : Entry l N) (hr : Entry r N)
    (rel : Quad.Same (N+1) (model l) (model r))
    (left : Rel.Run orig D l l') (right : Rel.Run opt D r r') : Agree l r l' r' N := by
  obtain ⟨el,er⟩ := pop_total hl hr
  obtain ⟨A,pa,ea⟩ := Core.Exec.run_all (fun _ _ _ _ st => st) el l' left
  obtain ⟨B,pb,eb⟩ := Core.Exec.run_all (fun _ _ _ _ st => st) er r' right
  obtain ⟨kl,same⟩ := Quad.pop_equiv rel pa pb
  obtain ⟨la,ma⟩ := effect hl ea
  obtain ⟨rb,mb⟩ := effect hr eb
  have key : l'.regs.read 8 = r'.regs.read 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [la.popped,rb.popped,kl]
  have ta := transfer ma same.1
  have tb := transfer mb same.2.1
  exact ⟨la,rb,key,by rw [la.node,rb.node,key],ta.1,tb.1,
    fun x => by rw [← ta.2,← tb.2,same.2.2]⟩

#print axioms pop_equiv
end London.Pop
