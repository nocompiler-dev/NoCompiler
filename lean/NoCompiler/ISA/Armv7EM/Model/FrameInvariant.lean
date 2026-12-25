import NoCompiler.ISA.Armv7EM.Model.CallerFrame

namespace NoCompiler.ISA.Armv7EM

/-- Every byte of a modular access belongs to some allowed region. -/
def coversBytes (rs : List Region32) (a : Addr32) (n : Nat) :=
  (List.range n).all fun j => rs.any fun r => (a + BitVec.ofNat 32 j - r.base).toNat < r.size

variable {prof : Profile} {c : Code} {P Q : Perm32} {s t : State} {i : Instr}

/-- Derive a smaller write frame without changing the caller's read permissions. -/
theorem Step.frame_of_writes (step : Step prof c P s t)
    (hi : c.instr s.pc = some i)
    (ok : ∀ {a n}, access prof i s = .wr a n → coversBytes Q.wr a n = true) :
    Frame Q s.mem t.mem := by
  cases step with
  | exec live inst allowed he =>
    cases Option.some.inj (hi.symm.trans inst)
    let R : Perm32 := ⟨P.rd ++ P.wr,Q.wr⟩
    have safe : InstrOk prof R i s := by
      unfold InstrOk at allowed ⊢
      cases ha : access prof i s <;> rw [ha] at allowed
      · contradiction
      · trivial
      · intro j hj
        obtain ⟨r,hr,hm⟩ := allowed j hj
        exact ⟨r,List.mem_append_left _ hr,hm⟩
      · have hw := ok ha
        simp only [coversBytes,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at hw
        exact hw
    exact (Step.exec live hi safe he).frame

/-- A local invariant bounds writes along any first-exit execution, including
loops and summarized calls. The invariant need only hold inside the domain. -/
theorem run_frame_of_invariant {step : State → State → Prop} {inside : State → Prop}
    {inv : State → Prop} (run : Core.Run step inside s t) (init : inv s)
    (advance : ∀ {u v}, inside u → inv u → step u v →
      Frame Q u.mem v.mem ∧ (inside v → inv v)) : Frame Q s.mem t.mem := by
  have start : inside s → inv s := fun _ => init
  clear init
  induction run with
  | done => exact fun _ _ => rfl
  | step h st _ ih =>
    obtain ⟨fr,next⟩ := advance h (start h) st
    exact fun x hx => (ih next x hx).trans (fr x hx)

end NoCompiler.ISA.Armv7EM
