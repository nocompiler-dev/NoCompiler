import Query
namespace London.Query
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {P : Plan} {s l r u v : State} {N : Nat} {p : Phase}

def Reach (P : Plan) (s l r : State) :=
  Pre P s ∧ Rel.RelEntry (domain false) (domain true) s ∧
  CSR.Prefix rust (domain false) s l ∧ CSR.Prefix packed (domain true) s r

theorem localRun {c sub : Code} {d : Dom} (ok : CSR.slice c d sub d = true)
    (h : Rel.Run c d l u) : Rel.Run sub d l u := by
  induction h with
  | done out => exact .done out
  | step hd st _ ih => exact .step hd (CSR.slice_step ok hd st) ih

theorem rowL : CSR.slice rust CSR.wholeB CSR.rust CSR.wholeB = true := by decide +kernel
theorem rowR : CSR.slice packed CSR.wholeQ CSR.packed CSR.wholeQ = true := by decide +kernel

-- Freeze both footprints at query entry, even though x21 changes roles.
def frozen (P : Plan) (s : State) : List Rel.ScratchRange :=
  P.work.map fun w => ⟨fun _ => w.start s,fun _ => w.bytes s⟩

theorem frozen_mem (P : Plan) (s t : State) (x : W) :
    Rel.ScratchRange.contains (frozen P s) t x ↔ Rel.ScratchRange.contains P.work s x := by
  simp [Rel.ScratchRange.contains,frozen]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,e⟩; exact ⟨a,h,e⟩
  · rintro ⟨a,h,e⟩; exact ⟨_,⟨a,h,rfl⟩,e⟩

structure RowSafety (P : Plan) (s l r : State) (i : W) : Prop where
  safe : CSR.SafeRow l (frozen P s) (fun _ => P.io s) (P.layout s) l r
  rowL : CSR.Row l i
  rowR : CSR.Row r i
  ptr : r.mem.canRead (CSR.frameSlot r) 8 = true
  first : CSR.PublicWord s P.io (CSR.loc l i)
  last : CSR.PublicWord s P.io (CSR.loc l (i+1))
  edge : CSR.startAt l i < CSR.startAt l (i+1) →
    CSR.PublicWord s P.io (CSR.loc l (CSR.offset l (CSR.startAt l i)))

def RowsSafe (P : Plan) :=
  ∀ s l r i, Reach P s l r → CSR.Start l i → CSR.Start r i → RowSafety P s l r i

theorem row_ok (safe : RowsSafe P) : Obligation P .row := by
  intro s l r u v h e pl pr cut left right
  cases cut with
  | @row _ _ i sl sr data =>
    have a := safe s l r i ⟨h,e,pl,pr⟩ sl sr
    have inv : CSR.Inv l (frozen P s) (size l) l r :=
      ⟨data.inv.1,data.inv.2.1,fun x hx => data.inv.2.2 x (fun m => hx ((frozen_mem P s l x).mpr m))⟩
    have cond : CSR.Conditions (frozen P s) (fun _ => P.io s) (P.layout s) i l r :=
      ⟨sl,sr,a.safe,inv,data.records,a.rowL,a.rowR,a.ptr,a.first,a.last,a.edge⟩
    obtain ⟨⟨records,obs,heaps,regs,_⟩,⟨pc,qc,lu,lv⟩,_⟩ :=
      CSR.whole_row cond (localRun rowL left) (localRun rowR right)
    refine ⟨.header,.header ⟨pc,qc,lu,lv⟩ ⟨⟨regs,heaps,?_⟩,records⟩⟩
    intro x hx
    exact obs.2.2.2 x (by simp [Spec.stackRegion,CSR.exitObs,Machine.Region.mem])
      (fun m => hx ((frozen_mem P s l x).mp m))

def StackSafe (P : Plan) :=
  ∀ s l r, Reach P s l r → At 0x225870 l r →
    CSR.PublicWord s P.io (Tables.off l 0xffffffffffffff90)

theorem header_ok (safe : StackSafe P) : Obligation P .header := by
  intro s l r u v h e pl pr cut left right
  cases cut with
  | header pc data =>
    have stack := safe s l r ⟨h,e,pl,pr⟩ pc
    have el := CSR.back_total (s:=l) (code:=rust) (by unfold CSR.backCode; decide +kernel)
      pc.left pc.liveL (CSR.back_read (by unfold CSR.backCode; decide +kernel) pc.left pc.liveL left)
    have er := CSR.back_total (s:=r) (code:=packed) (by unfold CSR.backCode; decide +kernel)
      pc.right pc.liveR (CSR.back_read (by unfold CSR.backCode; decide +kernel) pc.right pc.liveR right)
    have eu := Core.Exec.run_all (fun _ _ _ _ st => st) el u left
    have ev := Core.Exec.run_all (fun _ _ _ _ st => st) er v right
    subst u v
    have sz : n l = n r := data.inv.1.2 21 (by decide)
    have eq : l.mem.read64 (Tables.off l 0xffffffffffffff90) =
        r.mem.read64 (Tables.off r 0xffffffffffffff90) := by
      have fp := data.inv.1.2 29 (by decide)
      unfold Tables.off
      rw [← fp]
      exact CSR.word_eq (fun t ht => data.inv.2.2 _ (h.2.2.2 _ (stack t ht)))
    have after : Data P s (size l) (CSR.backState l) (CSR.backState r) := by
      refine ⟨⟨⟨data.inv.1.1,?_⟩,data.inv.2⟩,data.records⟩
      intro k hk
      by_cases k28 : k = 28
      · subst k; exact eq
      have k10 : k ≠ 10 := by bv_omega
      have same := data.inv.1.2 k hk
      simp only [CSR.backState,CSR.copySize,CSR.reload,I,State.writeReg64,
        RegFile.write,RegFile.read] at same ⊢
      simp at k28 k10
      simp [k28,k10,same]
    by_cases empty : n l = 0
    · refine ⟨.result,.result (pc:=0x225a88) ⟨?_,?_,rfl,rfl⟩ (.inr rfl) after⟩
      · unfold CSR.backState; rw [ite_eq_left empty]; rfl
      · unfold CSR.backState; rw [ite_eq_left (sz.symm.trans empty)]; rfl
    · have pos : 0 < size l := Nat.pos_of_ne_zero (fun z => empty (BitVec.eq_of_toNat_eq z))
      have e' : n r ≠ 0 := fun z => empty (sz.trans z)
      have nEq : size l = size l - 1 + 1 := by omega
      refine ⟨.pop,.pop (N:=size l - 1) ⟨?_,?_,rfl,rfl⟩ ?_ nEq sz⟩
      · unfold CSR.backState; rw [ite_eq_right empty]; rfl
      · unfold CSR.backState; rw [ite_eq_right e']; rfl
      · rw [← nEq]; exact after

#print axioms row_ok
#print axioms header_ok
end London.Query
