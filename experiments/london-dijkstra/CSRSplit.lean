import CSRRow
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def wholeB : Dom := DB ++ Relax.DB ++ Push.DB ++ nextB
def wholeQ : Dom := DQ ++ Relax.DQ ++ Push.DQ ++ nextQ

abbrev Prefix (c : Code) (d : Dom) :=
  Core.Steps (Step c NoCompiler.Perm.top) (InD d)

-- Check every byte position, including the unaligned ones where fetch fails.
def slice (c : Code) (d : Dom) (sub : Code) (part : Dom) : Bool :=
  part.all fun r => d.contains r && (List.range r.2).all fun k =>
    let pc := r.1 + BitVec.ofNat 64 k
    decide (c.fetch pc = sub.fetch pc)

variable {c sub : Code} {d part : Dom} {s a b : State}

theorem slice_fetch (ok : slice c d sub part = true) (pc : W) (h : part.mem pc) :
    c.fetch pc = sub.fetch pc := by
  obtain ⟨r,hr,hk⟩ := List.any_eq_true.mp h
  have eq := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)).2
  have k : (pc-r.1).toNat < r.2 := of_decide_eq_true hk
  have f := of_decide_eq_true (List.all_eq_true.mp eq _ (List.mem_range.mpr k))
  have e : r.1 + BitVec.ofNat 64 (pc-r.1).toNat = pc := by
    have id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp
    rw [id]
    bv_omega
  simpa only [e] using f

theorem slice_step (ok : slice c d sub part = true) (h : InD part s)
    (st : Step c NoCompiler.Perm.top s a) : Step sub NoCompiler.Perm.top s a := by
  have f := slice_fetch ok _ h.1
  cases st with
  | exec live ins perm run =>
    exact .exec live (by unfold instrAt at *; rw [← f]; exact ins) perm run
  | ext live ins perm run =>
    exact .ext live (by unfold extAt at *; rw [← f]; exact ins) perm run
  | svc live ins perm run =>
    exact .svc live (by unfold instrAt at *; rw [← f]; exact ins) perm run

theorem split_run (ok : slice c d sub part = true) (pre : Prefix c d s a)
    (run : Rel.Run c d a b) :
    ∃ m, Rel.Run sub part a m ∧ Prefix c d s m ∧ Rel.Run c d m b := by
  have inside : ∀ x, InD part x → InD d x := by
    have inc : Machine.Dom.sub part d := Machine.Dom.sub_of_ranges (List.all_eq_true.mpr
      (fun r hr => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)).1))
    exact fun x hx => ⟨inc _ hx.1,hx.2⟩
  obtain ⟨m,front,rest⟩ := Core.Run.splitAtExit inside run
  have lift : ∀ {p q}, Rel.Run c part p q → Rel.Run sub part p q ∧ Prefix c d p q := by
    intro p q h
    induction h with
    | done out => exact ⟨.done out,.refl _⟩
    | step hd st _ ih =>
      exact ⟨.step hd (slice_step ok hd st) ih.1,.step (inside _ hd) st ih.2⟩
  exact ⟨m,(lift front).1,pre.trans (lift front).2,rest⟩

theorem stop_run (out : ¬ InD d a) (run : Rel.Run c d a b) : b = a := by
  cases run with
  | done => rfl
  | step h => exact False.elim (out h)

theorem loadSliceB : slice rust wholeB rust DB = true := by decide +kernel
theorem relaxSliceB : slice rust wholeB Relax.rust Relax.DB = true := by decide +kernel
theorem pushSliceB : slice rust wholeB Push.left Push.DB = true := by decide +kernel
theorem advanceSliceB : slice rust wholeB rust nextB = true := by decide +kernel
theorem loadSliceQ : slice packed wholeQ packed DQ = true := by decide +kernel
theorem relaxSliceQ : slice packed wholeQ Relax.packed Relax.DQ = true := by decide +kernel
theorem pushSliceQ : slice packed wholeQ Push.right Push.DQ = true := by decide +kernel
theorem advanceSliceQ : slice packed wholeQ packed nextQ = true := by decide +kernel

#print axioms split_run
end London.CSR
