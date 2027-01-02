import NoCompiler.ISA.AArch64.Rel.Spec

namespace NoCompiler.ISA.AArch64.Rel
open Arm64 (State)

/-- Half-open entry-relative byte interval. Compute both endpoints in Nat
    so even overflow in the offset calculation is visible to Valid. -/
structure ScratchRange where
  start : State → Nat
  bytes : State → Nat

abbrev Footprint := State → Word → Prop

namespace ScratchRange

def contains (w : List ScratchRange) (s : State) (x : Word) : Prop :=
  ∃ a ∈ w, a.start s ≤ x.toNat ∧ x.toNat < a.start s + a.bytes s

def Valid (w : List ScratchRange) (io : Footprint) (s : State) : Prop :=
  (∀ a ∈ w, a.start s + a.bytes s ≤ 2^64) ∧
  ∀ x, io s x → ¬ contains w s x

end ScratchRange

/-- Keep the exact control, register and stack policy. The caller names
    the protected bytes independently of the optimization. -/
def Obs.EqScratch (o : Obs) (w : List ScratchRange) (s l r : State) : Prop :=
  o.withState l r (o.memory s l r (fun x eq => ¬ ScratchRange.contains w s x → eq))

/-- Validity is an obligation on every admissible entry, independent of
    whether its runs finish. As with PartialEquiv, this compares exit states.
    It does not establish trace equality or justify later scratch reads. -/
def PartialEquivWithScratch (cL : Code) (DL : Dom) (eL : Word)
    (cR : Code) (DR : Dom) (eR : Word) (pre : State → Prop) (o : Obs)
    (io : Footprint) (w : List ScratchRange) : Prop :=
  (∀ s : State, s.pc = eL → RelEntry DL DR s → pre s → ScratchRange.Valid w io s) ∧
  Core.PartialEquiv (Step cL Perm.top) (InD DL) (Step cR Perm.top) (InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s)
    (o.EqScratch w)

theorem scratch_empty_iff (cL : Code) (DL : Dom) (eL : Word)
    (cR : Code) (DR : Dom) (eR : Word) (pre : State → Prop) (o : Obs) (io : Footprint) :
    PartialEquivWithScratch cL DL eL cR DR eR pre o io [] ↔
      PartialEquiv cL DL eL cR DR eR pre o := by
  simp [PartialEquivWithScratch, PartialEquiv, Core.PartialEquiv, Obs.EqScratch,
    Obs.Eq, Obs.withState, Obs.memory, ScratchRange.Valid, ScratchRange.contains]

theorem Obs.EqScratch.protectedByte {o : Obs} {w : List ScratchRange} {s l r : State}
    {io : Footprint} (h : o.EqScratch w s l r) (valid : ScratchRange.Valid w io s)
    {x : Word} (pub : io s x) (live : ¬ (Spec.stackRegion s o.zone).mem x) :
    mem l x = mem r x := h.2.2.2 x live (valid.2 x pub)

/-- A client may use a representation invariant I. Its continuation proof
    must account for every observation, including any further scratch reads.
    T can include a trace of external effects. -/
theorem PartialEquivWithScratch.continueWith {cL cR : Code} {DL DR : Dom} {eL eR : Word}
    {pre : State → Prop} {o : Obs} {io : Footprint} {w : List ScratchRange}
    (h : PartialEquivWithScratch cL DL eL cR DR eR pre o io w)
    {T : Type} (I : State → State → State → Prop) (L R : State → T → Prop)
    (inv : ∀ s l r : State, s.pc = eL → RelEntry DL DR s → pre s →
      Run cL DL s l → Run cR DR (s.setPC eR) r → I s l r)
    (client : ∀ s l r a b, pre s → I s l r → o.EqScratch w s l r →
      L l a → R r b → a = b)
    {s l r : State} {a b : T} (pc : s.pc = eL) (entry : RelEntry DL DR s) (ok : pre s)
    (hl : Run cL DL s l) (hr : Run cR DR (s.setPC eR) r) (la : L l a) (rb : R r b) :
    a = b :=
  client s l r a b ok (inv s l r pc entry ok hl hr)
    (h.2 s l r ⟨pc,entry,ok⟩ hl hr) la rb

end NoCompiler.ISA.AArch64.Rel
