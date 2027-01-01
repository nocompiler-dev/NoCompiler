import CSRBack
namespace London.CSR
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- Include the shared loop header in the domain of each full ELF slice.
def regionB : Dom := wholeB ++ backD
def regionQ : Dom := wholeQ ++ backD

theorem rowSliceB : slice Tables.rust regionB rust wholeB = true := by decide +kernel
theorem rowSliceQ : slice Tables.packed regionQ packed wholeQ = true := by decide +kernel
theorem backSliceB : slice Tables.rust regionB Tables.rust backD = true := by decide +kernel
theorem backSliceQ : slice Tables.packed regionQ Tables.packed backD = true := by decide +kernel

variable {l r a b u v p q : State} {d : Layout} {i : W}
  {work : List Rel.ScratchRange} {io : Rel.Footprint}

-- A finished run through this load cannot have taken a memory fault.
theorem back_read {code : Code} (ins : backCode code) (pc : a.pc = 0x225870)
    (live : a.status = .Running) (run : Rel.Run code backD a b) :
    a.mem.canRead (Tables.off a 0xffffffffffffff90) 8 = true := by
  cases run with
  | done out => exact False.elim (out ⟨by rw [pc]; decide,live⟩)
  | step _ st _ =>
    have inst : instrAt code a.pc = some (.ldr .W64 .X64 false (.gpr 28)
        (.UnscaledOffset (.gpr 29) 0xffffffffffffff90)) := by rw [pc]; exact ins.1
    have ok := (Step.upstream (P0:=NoCompiler.Perm.top) inst
      (Machine.Perm.top_canRead _ 8) st).2.2
    change State.status (if (!a.mem.canRead (Tables.off a 0xffffffffffffff90) 8) then _ else
      _) = .Running at ok
    cases e : a.mem.canRead (Tables.off a 0xffffffffffffff90) 8 with
    | true => rfl
    | false => rw [e] at ok; contradiction

theorem region_split (h : Conditions work io d i l r)
    (hl : Rel.Run Tables.rust regionB l u) (hr : Rel.Run Tables.packed regionQ r v) :
    ∃ a b, Rel.Run rust wholeB l a ∧ Rel.Run packed wholeQ r b ∧
      u = backState a ∧ v = backState b := by
  obtain ⟨a,la,pa,ta⟩ := split_run rowSliceB (.refl _) hl
  obtain ⟨b,lb,pb,tb⟩ := split_run rowSliceQ (.refl _) hr
  obtain ⟨_,⟨pc,qc,sa,sb⟩,_⟩ := whole_row h la lb
  obtain ⟨x,ax,_,tx⟩ := split_run backSliceB pa ta
  obtain ⟨y,by',_,ty⟩ := split_run backSliceQ pb tb
  have ex := Core.Exec.run_all (fun _ _ _ _ st => st)
    (back_total backRust pc sa (back_read backRust pc sa ax)) x ax
  have ey := Core.Exec.run_all (fun _ _ _ _ st => st)
    (back_total backQuad qc sb (back_read backQuad qc sb by')) y by'
  subst x y
  refine ⟨a,b,la,lb,stop_run ?_ tx,stop_run ?_ ty⟩
  · intro hd
    have here := hd.1
    unfold backState at here
    split at here
    · exact (by decide : ¬ regionB.mem 0x225a88) here
    · exact (by decide : ¬ regionB.mem 0x22587c) here
  · intro hd
    have here := hd.1
    unfold backState at here
    split at here
    · exact (by decide : ¬ regionQ.mem 0x225a88) here
    · exact (by decide : ¬ regionQ.mem 0x22587c) here

def headerObs : Rel.Obs := ⟨[10],0⟩

-- x28 is restored from the stack. Require all eight bytes to be public.
theorem region_equiv (h : Conditions work io d i l r)
    (stack : PublicWord l io (Tables.off l 0xffffffffffffff90))
    (hl : Rel.Run Tables.rust regionB l u) (hr : Rel.Run Tables.packed regionQ r v) :
    headerObs.EqScratch work l u v ∧ count u = count v ∧
    Quad.Same (size u) (model u) (model v) ∧ Records d u.mem v.mem := by
  obtain ⟨a,b,la,lb,eu,ev⟩ := region_split h hl hr
  obtain ⟨⟨records,obs,heaps,_,pub⟩,_,stable⟩ := whole_row h la lb
  subst u v
  have sz : n a = n b := obs.2.2.1 21 (by decide)
  have fp : a.regs.read 29 = b.regs.read 29 := obs.2.2.1 29 (by decide)
  have publicA : PublicWord l io (Tables.off a 0xffffffffffffff90) := by
    unfold Tables.off; rw [stable]; exact stack
  have eq : a.mem.read64 (Tables.off a 0xffffffffffffff90) =
      b.mem.read64 (Tables.off b 0xffffffffffffff90) := by
    have addr : Tables.off b 0xffffffffffffff90 = Tables.off a 0xffffffffffffff90 := by
      unfold Tables.off; rw [fp]
    rw [addr]
    exact word_eq (fun t ht => pub _ (publicA t ht))
  refine ⟨⟨?_,rfl,?_,obs.2.2.2⟩,sz,heaps,records⟩
  · change (if n a = 0 then (0x225a88 : W) else 0x22587c) =
      (if n b = 0 then 0x225a88 else 0x22587c)
    rw [sz]
  · intro k hk
    simp only [headerObs,preservedRegs,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sz
    · exact obs.2.2.1 19 (by decide)
    · exact obs.2.2.1 20 (by decide)
    · exact obs.2.2.1 21 (by decide)
    · exact obs.2.2.1 22 (by decide)
    · exact obs.2.2.1 23 (by decide)
    · exact obs.2.2.1 24 (by decide)
    · exact obs.2.2.1 25 (by decide)
    · exact obs.2.2.1 26 (by decide)
    · exact obs.2.2.1 27 (by decide)
    · exact eq
    · exact obs.2.2.1 29 (by decide)
    · exact obs.2.2.1 31 (by decide)

theorem common_region (work : List Rel.ScratchRange) (io : Rel.Footprint) :
    Rel.PartialEquivWithScratch Tables.rust regionB 0x2259c4 Tables.packed regionQ 0x2259c4
      (fun s => PublicWord s io (Tables.off s 0xffffffffffffff90) ∧
        ∃ d i, Conditions work io d i s s) headerObs io work := by
  constructor
  · rintro s _ _ ⟨_,d,i,h⟩
    exact h.safe.valid
  rintro s a b ⟨pc,_,stack,d,i,h⟩ left right
  change Rel.Run Tables.packed regionQ (s.setPC 0x2259c4) b at right
  rw [← pc] at right
  exact (region_equiv h stack left right).1

-- The actual poststates of the combined region directly enter the pop.
theorem region_pop {N : Nat} (h : Conditions work io d i l r)
    (stack : PublicWord l io (Tables.off l 0xffffffffffffff90))
    (hl : Rel.Run Tables.rust regionB l u) (hr : Rel.Run Tables.packed regionQ r v)
    (sz : size u = N+1) (bl : HeapBounds u) (br : HeapBounds v)
    (pl : Rel.Run Pop.orig Pop.D u p) (pr : Rel.Run Pop.opt Pop.D v q) :
    Pop.Agree u v p q N := by
  obtain ⟨_,same,heaps,_⟩ := region_equiv h stack hl hr
  obtain ⟨a,b,_,_,eu,ev⟩ := region_split h hl hr
  rw [sz] at heaps
  subst u v
  have eq : n a = n b := same
  have sb : size b = N+1 := (congrArg BitVec.toNat eq.symm).trans sz
  have ba : HeapBounds a := ⟨bl.small,bl.cap,bl.rd,bl.wr⟩
  have bb : HeapBounds b := ⟨br.small,br.cap,br.rd,br.wr⟩
  exact Pop.pop_equiv (pop_entry ba sz) (pop_entry bb sb) heaps pl pr

#print axioms region_pop
#print axioms common_region
#print axioms back_read
#print axioms region_split
#print axioms region_equiv
end London.CSR
