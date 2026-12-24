import NoCompiler.ISA.Armv7EM.Model.Adequacy
import NoCompiler.Core.Equiv

namespace NoCompiler.ISA.Armv7EM

/-- Check all four bytes, including unaligned words and modular address wrap. -/
def separatesWords (P : Perm32) (words : List Addr32) : Bool :=
  words.all fun a => (List.range 4).all fun j => P.wr.all fun r =>
    r.size ≤ (a + BitVec.ofNat 32 j - r.base).toNat

theorem Frame.word {P : Perm32} {m m' : Addr32 → Byte} {words : List Addr32} {a : Addr32}
    (frame : Frame P m m') (sep : separatesWords P words = true) (ha : a ∈ words) :
    read32 m' a = read32 m a := by
  simp only [separatesWords, List.all_eq_true, List.mem_range, decide_eq_true_eq] at sep
  refine congrArg (BitVec.ofNat 32) (readLE_congr fun j hj => frame _ ?_)
  rintro ⟨r, hr, hit⟩
  exact Nat.not_lt.mpr (sep a ha j hj r hr) hit

variable {prof : Profile} {c : Code} {P Q : Perm32} {D : Dom32} {s t : State}

/-- The run can use the caller's permissions. Permissions guard a step but
do not affect the resulting state. The image and profile must agree. -/
theorem execP_run_post {post : State → Prop}
    (safe : ExecP prof c Q D post s) (run : Core.Run (Step prof c P) (InD D) s t) :
    post t := by
  induction run with
  | done outside =>
    cases safe 1 with
    | done h => exact h.2
    | step inside _ _ => exact False.elim (outside inside)
  | step inside st _ ih =>
    apply ih
    intro n
    cases safe (n + 1) with
    | done h => exact False.elim (h.1 inside)
    | step _ next cont =>
      obtain ⟨_, enabled⟩ := next
      exact cont _ (enabled.restrict st)

theorem run_frame (run : Core.Run (Step prof c P) (InD D) s t) : Frame P s.mem t.mem := by
  induction run with
  | done => exact fun _ _ => rfl
  | step _ st _ ih => exact fun x h => (ih x h).trans (st.frame x h)

theorem VerifiedImgFP.run_post {α : Type} {entry : Addr32} {sp : Spec α} {a : α}
    (verified : VerifiedImgFP prof c D entry sp)
    (he : Entry D entry s) (hp : sp.pre a s) (protectedCode : Protected c (sp.perm a s))
    (run : Core.Run (Step prof c P) (InD D) s t) :
    sp.Done a s t ∧ Frame (sp.perm a s) s.mem t.mem :=
  execP_run_post (verified a s he hp protectedCode) run

end NoCompiler.ISA.Armv7EM
