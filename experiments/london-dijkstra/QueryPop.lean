import QueryLoop
namespace London.Query
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {P : Plan} {s l r u v : State} {N : Nat}

theorem popL : CSR.slice rust (Phase.dom false .pop) orig (Phase.dom false .pop) = true :=
  by decide +kernel
theorem popR : CSR.slice packed Pop.D opt Pop.D = true := by decide +kernel

-- The original pop image ends before the replacement's short-child block.
theorem small_pc (st : Step orig NoCompiler.Perm.top l u) : (Phase.dom false .pop).mem l.pc := by
  have hit : ∃ w, orig.fetch l.pc = some w := by
    cases f : orig.fetch l.pc with
    | some w => exact ⟨w,rfl⟩
    | none =>
      cases st with
      | exec _ hi _ _ | ext _ hi _ _ | svc _ hi _ _ => simp [instrAt,extAt,f] at hi
  obtain ⟨w,h⟩ := hit
  have m := Code.fetch_mem h 0 (by decide)
  change orig.mem (l.pc + 0#64) at m
  rw [BitVec.add_zero] at m
  exact List.any_eq_true.mpr ⟨(0x22587c,148),List.Mem.head _,decide_eq_true m⟩

theorem extend_pop {Q : State → Prop} (ex : Exec orig NoCompiler.Perm.top Pop.D Q l)
    (run : Rel.Run orig (Phase.dom false .pop) l u) : Rel.Run orig Pop.D l u := by
  induction run with
  | done out =>
    cases ex with
    | done h => exact .done h.1
    | step hd st _ => exact False.elim (out ⟨small_pc st.choose_spec,hd.2⟩)
  | step hd st _ ih =>
    have big : InD Pop.D _ :=
      ⟨Machine.Dom.sub_of_ranges (D:=Phase.dom false .pop) (E:=Pop.D) (by decide) _ hd.1,hd.2⟩
    cases ex with
    | done h => exact False.elim (h.1 big)
    | step _ _ k => exact .step big st (ih (k _ st))

structure HeapSafe (P : Plan) (s l : State) (N : Nat) : Prop where
  small : N < 2^60
  cap : N+1 < (len l).toNat
  rd : ∀ k, k ≤ N+1 → l.mem.canRead (addr l (w k)) 8 = true
  wr : ∀ k, 1 ≤ k → k ≤ N+1 → l.mem.canWrite (addr l (w k)) 8 = true
  privateBytes : ∀ k, 1 ≤ k → k ≤ N+1 → ∀ b : W, b < 8 →
    Rel.ScratchRange.contains P.work s (addr l (w k)+b)
  separate : ∀ k, (P.layout s).live k → ∀ p ∈ [(P.layout s).distance k,
    (P.layout s).parent k,(P.layout s).packed k], Relax.Outside l N p

def PopsSafe (P : Plan) :=
  ∀ s l r N, Reach P s l r → At 0x22587c l r → (count l).toNat = N+1 →
    count l = count r → HeapSafe P s l N ∧ HeapSafe P s r N

theorem kept {p : W} (eff : Effect l u N) (sep : Relax.Outside l N p) :
    u.mem.read64 p = l.mem.read64 p := by
  apply CSR.word_eq
  intro i hi
  apply eff.frame
  intro k _ hk b hb e
  exact sep k hk b i hb hi e.symm

theorem pop_ok (safe : PopsSafe P) : Obligation P .pop := by
  intro s l r u v h e pl pr cut left right
  cases cut with
  | @pop _ _ N pc data sz same =>
    obtain ⟨a,b⟩ := safe s l r N ⟨h,e,pl,pr⟩ pc sz same
    have hl : Entry l N := ⟨pc.left,pc.liveL,sz,a.small,a.cap,a.rd,a.wr⟩
    have hr : Entry r N := ⟨pc.right,pc.liveR,(congrArg BitVec.toNat same.symm).trans sz,
      b.small,b.cap,b.rd,b.wr⟩
    have lp := extend_pop (pop_total hl hr).1 (localRun popL left)
    have res := pop_equiv hl hr data.inv.2.1 lp (localRun popR right)
    have le := res.left
    have re := res.right
    refine ⟨.filter,.filter ⟨le.pc,re.pc,le.running,re.running⟩ ?_ res.key⟩
    rw [le.remaining]
    refine ⟨⟨⟨le.sp.trans (data.inv.1.1.trans re.sp.symm),?_⟩,res.heaps,?_⟩,?_⟩
    · intro k hk
      by_cases h19 : k = 19
      · subst k; exact res.node
      by_cases h21 : k = 21
      · subst k; exact BitVec.eq_of_toNat_eq (le.remaining.trans re.remaining.symm)
      rw [le.untouched k (by bv_omega) (.inr (by bv_omega)) h19 h21,
          re.untouched k (by bv_omega) (.inr (by bv_omega)) h19 h21]
      exact data.inv.1.2 k hk
    · intro z hz
      rw [le.frame z (fun k lo hi t ht eq => hz (eq.symm ▸ a.privateBytes k lo hi t ht)),
        re.frame z (fun k lo hi t ht eq => hz (eq.symm ▸ b.privateBytes k lo hi t ht))]
      exact data.inv.2.2 z hz
    · intro k hk
      rw [kept le (a.separate k hk _ (List.Mem.head _)),
        kept le (a.separate k hk _ (List.Mem.tail _ (List.Mem.head _))),
        kept re (b.separate k hk _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))]
      exact data.records k hk

#print axioms pop_ok
end London.Query
