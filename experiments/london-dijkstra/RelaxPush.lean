import RelaxEquiv
namespace London.Relax
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- The next heap slot is allocated and disjoint from all stores to the tables.
structure Room (s : State) (N : Nat) : Prop where
  sz : size s = N
  small : N+1 < 2^60
  cap : N+1 < (len s).toNat
  rd : ∀ k, k ≤ N+1 → s.mem.canRead (addr s (w k)) 8 = true
  wr : ∀ k, 1 ≤ k → k ≤ N+1 → s.mem.canWrite (addr s (w k)) 8 = true

def Outside (s : State) (N : Nat) (x : W) :=
  ∀ k, k ≤ N+1 → Apart (addr s (w k)) x

structure Space (l r : State) (N : Nat) : Prop where
  lroom : Room l N
  rroom : Room r N
  cost : Outside l N (slot l (cost l))
  prev : Outside l N (slot l (prev l))
  packed : Outside r N (slot r (table r))

variable {l r s : State} {N : Nat}

theorem Room.inc (h : Room s N) : (n s + 1).toNat = N+1 := by
  have sm := h.small
  have sz : (n s).toNat = N := h.sz
  simp [BitVec.toNat_add,sz]; omega

theorem ready {pc a c d : W} {f : PState} {m : Memory} (h : Room s N)
    (reads : ∀ k, k ≤ N+1 → m.canRead (addr s (w k)) 8 = true)
    (writes : ∀ k, 1 ≤ k → k ≤ N+1 → m.canWrite (addr s (w k)) 8 = true) :
    Ready (R s pc f m a c d (n s + 1)) N pc := by
  have sz : size (R s pc f m a c d (n s + 1)) = N+1 := h.inc
  refine ⟨rfl,rfl,sz,?_,?_,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · rw [sz]; exact h.small
  · rw [sz]; exact h.cap
  · rw [sz]; exact reads
  · rw [sz]; exact writes

theorem ready_after (h : Entry l r) (room : Space l r N) (lt : improve l)
    (rel : Quad.Same N (model l) (model r)) :
    Ready (afterB l) N 0x225a30 ∧ Ready (afterQ r) N 0x225a1c ∧
    (afterB l).pstate = cmp (n (afterB l)) 2 ∧
    incoming (afterB l) = incoming (afterQ r) ∧
    Quad.Same N (model (afterB l)) (model (afterQ r)) := by
  have eq : candidate l = candidate r := by unfold candidate; rw [h.distEq,h.edgeEq]
  have lt' : candidate r < Pop.w32 (previousWord r) := by
    rw [← eq,← h.costEq]; exact lt
  have leftEq : ∀ k, k ≤ N → model l k = model (afterB l) k := by
    intro k hk
    rw [afterB,ite_eq_left lt]
    apply congrArg BitVec.toNat
    exact ((preserved _ _ _ _ (room.prev k (by omega))).trans
      (preserved _ _ _ _ (room.cost k (by omega)))).symm
  have rightEq : ∀ k, k ≤ N → model r k = model (afterQ r) k := by
    intro k hk
    rw [afterQ,ite_eq_left lt']
    apply congrArg BitVec.toNat
    exact (preserved _ _ _ _ (room.packed k (by omega))).symm
  have ta := transfer leftEq rel.1
  have tb := transfer rightEq rel.2.1
  refine ⟨?_,?_,?_,?_,ta.1,tb.1,fun x => by rw [← ta.2,← tb.2,rel.2.2]⟩
  · rw [afterB,ite_eq_left lt]
    exact ready room.lroom
      (fun k hk => canRead_write64 (canRead_write64 (room.lroom.rd k hk)))
      (fun k lo hi => canWrite_write64 (canWrite_write64 (room.lroom.wr k lo hi)))
  · rw [afterQ,ite_eq_left lt']
    exact ready room.rroom
      (fun k hk => canRead_write64 (room.rroom.rd k hk))
      (fun k lo hi => canWrite_write64 (room.rroom.wr k lo hi))
  · rw [afterB,ite_eq_left lt]; rfl
  · rw [afterB,ite_eq_left lt,afterQ,ite_eq_left lt']
    change newKey l = newKey r
    unfold newKey; rw [eq,h.nodeEq]

-- Compose the two real machine regions at the actual intermediate states.
theorem insert_after_relax {x y : State} (h : Entry l r) (room : Space l r N)
    (lt : improve l) (rel : Quad.Same N (model l) (model r))
    (hl : Rel.Run rust DB l x) (hr : Rel.Run packed DQ r y) :
    Agree l r x y ∧
    Exec Push.left NoCompiler.Perm.top Push.DB (Push.Post x 0x225a80 (resulting x Quad.binary N)) x ∧
    Exec Push.right NoCompiler.Perm.top Push.DQ (Push.Post y 0x225a58 (resulting y Quad.quad N)) y ∧
    ∀ x' y', Rel.Run Push.left Push.DB x x' → Rel.Run Push.right Push.DQ y y' →
      Push.Effect x x' 0x225a80 ∧ Push.Effect y y' 0x225a58 ∧
      Quad.Same (N+1) (model x') (model y') := by
  refine ⟨relax_equiv h hl hr,?_⟩
  have el := Core.Exec.run_all (fun _ _ _ _ st => st) (bin_total h) x hl
  have er := Core.Exec.run_all (fun _ _ _ _ st => st) (four_total h) y hr
  subst x y
  obtain ⟨a,b,f,key,same⟩ := ready_after h room lt rel
  have total := Push.push_total a b f
  exact ⟨total.1,total.2,fun _ _ => Push.push_equiv a b f key same⟩

#print axioms insert_after_relax
end London.Relax
