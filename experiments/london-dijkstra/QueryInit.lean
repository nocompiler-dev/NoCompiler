import QueryFilter
namespace London.Query
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop London.Push
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
variable {P : Plan} {s l r u v : State}

def seed (s : State) := {s with pc := 0x22587c, mem := s.mem.write64 (base s+8) (Tables.src s)}

theorem seed_total {code : Code} {quad : Bool}
    (store : instrAt code 0x225868 = some (.str .X64 (.gpr 24) (.Offset (.gpr 22) 8)))
    (jump : instrAt code 0x22586c = some (.b 16))
    (pc : s.pc = 0x225868) (live : s.status = .Running)
    (wr : s.mem.canWrite (base s+8) 8 = true) :
    Exec code NoCompiler.Perm.top (Phase.dom quad .init) (· = seed s) s := by
  let t := {s with pc := 0x22586c,mem := (seed s).mem}
  have first : Steps (Phase.dom quad .init) code s t := by
    refine Push.single (.str .X64 (.gpr 24) (.Offset (.gpr 22) 8)) (by rw [pc]; cases quad <;> decide) live live
      (by rw [pc]; exact store) (Machine.Perm.top_canWrite _ 8) ?_
    change (if (!s.mem.canWrite (base s+8) 8) then _ else _) = _
    rw [wr]
    change {s with pc := s.pc+4,mem := (seed s).mem} = _
    rw [pc]; rfl
  have second : Steps (Phase.dom quad .init) code t (seed s) := by
    exact Push.single (.b 16) (by change (Phase.dom quad .init).mem 0x22586c; cases quad <;> decide)
      live live jump trivial rfl
  apply first.trans second _
  exact .done ⟨fun h => (by cases quad <;> decide : ¬ (Phase.dom quad .init).mem 0x22587c) h.1,rfl⟩

structure Initial (P : Plan) (s : State) : Prop where
  entry : Tables.Init s s
  wr : s.mem.canWrite (base s+8) 8 = true
  fits : Tables.src s = (Quad.low (Tables.src s)).zeroExtend 64
  cost : (P.layout s).distance (Tables.src s) = Tables.atSrc s (n s)
  parent : (P.layout s).parent (Tables.src s) = Tables.atSrc s (Tables.prev s)
  packed : (P.layout s).packed (Tables.src s) = Tables.atSrc s (n s)
  cells : Rel.ScratchRange.Valid Tables.cells P.io s
  privateCells : ∀ x, Rel.ScratchRange.contains Tables.cells s x →
    Rel.ScratchRange.contains P.work s x
  reset : ∀ k, (P.layout s).live k → k ≠ Tables.src s →
    (P.layout s).distance k = (P.layout s).packed k ∧
    s.mem.read64 ((P.layout s).distance k) = 0xffffffff ∧
    CSR.Disjoint Tables.cells s ((P.layout s).distance k)
  separate : ∀ k, (P.layout s).live k →
    Relax.Apart ((P.layout s).distance k) (base s+8) ∧
    Relax.Apart ((P.layout s).parent k) (base s+8) ∧
    Relax.Apart ((P.layout s).packed k) (base s+8)

theorem init_ok (safe : ∀ s, Pre P s → Initial P s) : Obligation P .init := by
  intro s l r u v h e pl pr cut left right
  cases cut with
  | init pc =>
    have a := safe s h
    obtain ⟨x,hx,_,tx⟩ := CSR.split_run (sub:=Tables.rust) (part:=Tables.DT)
      (by decide +kernel) (.refl _) left
    obtain ⟨y,hy,_,ty⟩ := CSR.split_run (sub:=Tables.packed) (part:=Tables.DT)
      (by decide +kernel) (.refl _) right
    have normal := (Tables.common pc.left pc.liveL).1
    rw [← normal] at hx hy
    obtain ⟨_,_,_,_,_,_,_,zero,par,packedWord⟩ := Tables.init_equiv a.entry hx hy
    obtain ⟨rfl,rfl⟩ := (Tables.init_total a.entry).runs hx hy
    have el := seed_total (s:=Tables.initB s) (quad:=false) (code:=rust)
      (by decide +kernel) (by decide +kernel) rfl rfl
      (canWrite_write64 (canWrite_write64 a.wr))
    have er := seed_total (s:=Tables.initQ s) (quad:=true) (code:=packed)
      (by decide +kernel) (by decide +kernel) rfl rfl (canWrite_write64 a.wr)
    have eu := Core.Exec.run_all (fun _ _ _ _ st => st) el u tx
    have ev := Core.Exec.run_all (fun _ _ _ _ st => st) er v ty
    subst u v
    have fl : Relax.Frame Tables.cells s (Tables.initB s) := by
      intro z hz
      exact (Tables.unchanged a.cells hz Tables.prev (List.Mem.tail _ (List.Mem.head _))
        (s.mem.write64 (Tables.atSrc s (n s)) 0) (Tables.src s)).trans
        (Tables.unchanged a.cells hz n (List.Mem.head _) s.mem 0)
    have fr : Relax.Frame Tables.cells s (Tables.initQ s) := by
      intro z hz
      exact Tables.unchanged a.cells hz n (List.Mem.head _) s.mem (Tables.src s <<< 32)
    have sp : (seed (Tables.initB s)).sp = (seed (Tables.initQ s)).sp := by change s.sp = s.sp; rfl
    have sizeL : count (seed (Tables.initB s)) = 1 := rfl
    have sizeR : count (seed (Tables.initQ s)) = 1 := rfl
    refine ⟨.pop,.pop (N:=0) ⟨rfl,rfl,rfl,rfl⟩ ⟨⟨⟨sp,?_⟩,?_,?_⟩,?_⟩ (congrArg BitVec.toNat sizeL) (sizeL.trans sizeR.symm)⟩
    · intro k hk
      have ne : k ≠ 9 := by bv_omega
      simp at ne
      simp [seed,Tables.initB,Tables.initQ,Tables.R,RegFile.read,ne]
    · refine ⟨fun k lo hi => by omega,fun k lo hi => by omega,?_⟩
      have root (t : State) : model (seed t) 1 = (Tables.src t).toNat :=
        congrArg BitVec.toNat (Pop.same t.mem (base t+8) (Tables.src t))
      intro k
      have lb : (Tables.src (Tables.initB s)).toNat = (Tables.src s).toNat := rfl
      have rb : (Tables.src (Tables.initQ s)).toNat = (Tables.src s).toNat := rfl
      simp only [Quad.tally,root,lb,rb]
    · intro z hz
      have no := fun m => hz (a.privateCells z m)
      have before := (fl z no).trans (fr z no).symm
      change (((Tables.initB s).mem.write64 (base s+8) (Tables.src s)).read8 z) =
        (((Tables.initQ s).mem.write64 (base s+8) (Tables.src s)).read8 z)
      simp only [Memory.write64,Adequacy.read8_write8,before]
    · intro k hk
      obtain ⟨dc,dp,dq⟩ := a.separate k hk

      simp only [seed]
      simp only [show base (Tables.initB s) = base s from rfl,
        show base (Tables.initQ s) = base s from rfl,
        show Tables.src (Tables.initQ s) = Tables.src s from rfl,
        show Tables.src (Tables.initB s) = Tables.src s from rfl,
        Relax.preserved _ _ _ _ dc,Relax.preserved _ _ _ _ dp,Relax.preserved _ _ _ _ dq]
      by_cases src : k = Tables.src s
      · subst k
        rw [a.cost,a.parent,a.packed,zero,par,packedWord]
        have unpack := Quad.unpack 0 (Quad.low (Tables.src s))
        exact ⟨(congrArg (fun w => w.1.zeroExtend 64) unpack).symm,
          fun _ => a.fits.trans (congrArg (fun w => w.2.zeroExtend 64) unpack).symm⟩
      · obtain ⟨same,reset,disj⟩ := a.reset k hk src
        rw [← same,CSR.word_eq (fun t ht => fl _ (disj t ht)),
          CSR.word_eq (fun t ht => fr _ (disj t ht)),reset]
        exact ⟨by decide,fun hn => (hn rfl).elim⟩

#print axioms init_ok
end London.Query
