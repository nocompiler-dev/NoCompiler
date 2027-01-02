import CSRContract
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def backD : Dom := [(0x225870,12)]
def reload (s : State) :=
  s.writeReg64 (.gpr 28) (s.mem.read64 (Tables.off s 0xffffffffffffff90))
def copySize (s : State) := (reload s).writeReg64 (.gpr 10) (n s)
def backState (s : State) :=
  I (copySize s) (if n s = 0 then 0x225a88 else 0x22587c) s.pstate

def backCode (code : Code) : Prop :=
  instrAt code 0x225870 = some (.ldr .W64 .X64 false (.gpr 28)
    (.UnscaledOffset (.gpr 29) 0xffffffffffffff90)) ∧
  instrAt code 0x225874 = some (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 21) .LSL 0) ∧
  instrAt code 0x225878 = some (.cbz .W64 false (.gpr 21) 0x210)

theorem backRust : backCode Tables.rust := by unfold backCode; decide +kernel
theorem backQuad : backCode Tables.packed := by unfold backCode; decide +kernel

variable {s l r a b u v p q : State} {d : Layout} {i : W}
  {work : List Rel.ScratchRange} {io : Rel.Footprint}

theorem back_total {code : Code} (ins : backCode code) (pc : s.pc = 0x225870)
    (live : s.status = .Running) (rd : s.mem.canRead (Tables.off s 0xffffffffffffff90) 8 = true) :
    Exec code NoCompiler.Perm.top backD (· = backState s) s := by
  have e : s = I s 0x225870 s.pstate := by unfold I; rw [← pc,← live]
  conv => rhs; rw [e]
  have first : Push.Steps backD code (I s 0x225870 s.pstate) (I (reload s) 0x225874 s.pstate) := by
    refine Push.single _ (by change backD.mem 0x225870; decide) rfl rfl ins.1
      (Machine.Perm.top_canRead _ 8) ?_
    change (if (!s.mem.canRead (Tables.off s 0xffffffffffffff90) 8) then _ else _) = _
    rw [rd]; rfl
  have second : Push.Steps backD code (I (reload s) 0x225874 s.pstate)
      (I (copySize s) 0x225878 s.pstate) := by
    refine Push.single _ (by change backD.mem 0x225874; decide) rfl rfl ins.2.1 trivial ?_
    change ((I (reload s) 0x225874 s.pstate).writeReg64 (.gpr 10)
      (0 ||| (n s <<< 0))).advancePC = _
    rw [mov]; rfl
  have third : Push.Steps backD code (I (copySize s) 0x225878 s.pstate) (backState s) := by
    refine Push.single _ (by change backD.mem 0x225878; decide) rfl rfl ins.2.2 trivial ?_
    change (if (n s == 0) then _ else _) = _
    simp only [beq_iff_eq,backState]
    split <;> rfl
  apply first.trans (second.trans third) _
  refine .done ⟨fun h => ?_,rfl⟩
  have here := h.1
  unfold backState at here
  split at here
  · exact (by decide : ¬ backD.mem 0x225a88) here
  · exact (by decide : ¬ backD.mem 0x22587c) here

theorem row_back (h : Conditions work io d i l r)
    (left : Rel.Run rust wholeB l a) (right : Rel.Run packed wholeQ r b)
    (rl : a.mem.canRead (Tables.off a 0xffffffffffffff90) 8 = true)
    (rr : b.mem.canRead (Tables.off b 0xffffffffffffff90) 8 = true)
    (hl : Rel.Run Tables.rust backD a u) (hr : Rel.Run Tables.packed backD b v) :
    u = backState a ∧ v = backState b ∧ n a = n b ∧
    u.pc = v.pc ∧ count u = count v ∧ Quad.Same (size a) (model u) (model v) ∧
    Records d u.mem v.mem := by
  obtain ⟨⟨recEq,obs,heaps,_⟩,⟨pa,pb,la,lb⟩,_⟩ := whole_row h left right
  have sz : n a = n b := obs.2.2.1 21 (by decide)
  have eu := Core.Exec.run_all (fun _ _ _ _ st => st) (back_total backRust pa la rl) u hl
  have ev := Core.Exec.run_all (fun _ _ _ _ st => st) (back_total backQuad pb lb rr) v hr
  subst u v
  refine ⟨rfl,rfl,sz,?_,sz,heaps,recEq⟩
  change (if n a = 0 then (0x225a88 : W) else 0x22587c) =
    (if n b = 0 then 0x225a88 else 0x22587c)
  rw [sz]

-- Only allocation facts at the end of the row are needed for the next pop.
structure HeapBounds (s : State) : Prop where
  small : size s ≤ 2^60
  cap : size s < (len s).toNat
  rd : ∀ k, k ≤ size s → s.mem.canRead (addr s (w k)) 8 = true
  wr : ∀ k, 1 ≤ k → k ≤ size s → s.mem.canWrite (addr s (w k)) 8 = true

theorem pop_entry {N : Nat} (bounds : HeapBounds s) (sz : size s = N+1) :
    Pop.Entry (backState s) N := by
  have nz : n s ≠ 0 := by
    intro e
    unfold size at sz
    rw [e] at sz
    simp at sz
  refine ⟨?_,rfl,sz,?_,?_,?_,?_⟩
  · unfold backState; rw [ite_eq_right nz]; rfl
  · have := bounds.small; omega
  · rw [← sz]; exact bounds.cap
  · rw [← sz]; exact bounds.rd
  · rw [← sz]; exact bounds.wr

theorem row_pop {N : Nat} (h : Conditions work io d i l r)
    (left : Rel.Run rust wholeB l a) (right : Rel.Run packed wholeQ r b)
    (rl : a.mem.canRead (Tables.off a 0xffffffffffffff90) 8 = true)
    (rr : b.mem.canRead (Tables.off b 0xffffffffffffff90) 8 = true)
    (hl : Rel.Run Tables.rust backD a u) (hr : Rel.Run Tables.packed backD b v)
    (sz : size a = N+1) (bl : HeapBounds a) (br : HeapBounds b)
    (pl : Rel.Run Pop.orig Pop.D u p) (pr : Rel.Run Pop.opt Pop.D v q) :
    Pop.Agree u v p q N := by
  obtain ⟨eu,ev,eq,_,_,heaps,_⟩ := row_back h left right rl rr hl hr
  subst u v
  have sb : size b = N+1 := (congrArg BitVec.toNat eq.symm).trans sz
  rw [sz] at heaps
  exact Pop.pop_equiv (pop_entry bl sz) (pop_entry br sb) heaps pl pr

#print axioms row_pop
#print axioms back_total
#print axioms row_back
end London.CSR
