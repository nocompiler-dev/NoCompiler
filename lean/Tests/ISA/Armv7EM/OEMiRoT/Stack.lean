import Tests.ISA.Armv7EM.OEMiRoT.Bridge

/-! The three ordinary returns on the dispatcher graph. The proof reduces
the saved-link obligation to restoring the frame base and not overwriting
the single stacked word between the prologue and epilogue. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

private theorem paired {s : State} (u : State) (m : Addr32 → Byte) (a : Addr32)
    (rs : List Reg4) (noPC : Reg4.pc ∉ rs) (m' : Addr32 → Byte)
    (same : read32 m' (a + BitVec.ofNat 32 (4 * rs.length)) =
      read32 (storeRegs m a s (rs ++ [Reg4.lr])) (a + BitVec.ofNat 32 (4 * rs.length))) :
    (loadRegs u m' a (rs ++ [Reg4.pc])).2 = some (s.reg Reg4.lr) := by
  induction rs generalizing u a m with
  | nil =>
    simp [storeRegs, read32, readLE_writeLE_same _ _ _ (by decide : 4 ≤ 2^32)] at same
    simp [loadRegs, read32, same, Nat.mod_eq_of_lt (s.reg Reg4.lr).isLt]
  | cons r rs ih =>
    simp at noPC
    obtain ⟨hne,hn⟩ := noPC
    simp only [List.cons_append, loadRegs, Ne.symm hne, ite_false]
    refine ih _ (writeLE m a (s.reg r).toNat 4) _ hn ?_
    simp only [List.cons_append, List.length_cons, storeRegs] at same
    rw [show a + BitVec.ofNat 32 (4 * (rs.length + 1)) =
        a + 4#32 + BitVec.ofNat 32 (4 * rs.length) by bv_omega] at same
    exact same

structure Layout where
  callPC : Addr32
  entry : Addr32
  exitPC : Addr32
  off : Int
  pushMask : BitVec 16
  popMask : BitVec 16
  width : Nat
  saved : List Reg4

def layouts : List Layout :=
  [⟨0x0c0051b6,0x0c0007e0,0x0c0008a2,-18906,0x4030,0x8030,2,[4,5]⟩,
   ⟨0x0c005344,0x0c00837c,0x0c008408,12340,0x41f0,0x81f0,4,[4,5,6,7,8]⟩,
   ⟨0x0c0083cc,0x0c007a68,0x0c008368,-2408,0x4ff0,0x8ff0,4,[4,5,6,7,8,9,10,11]⟩]

def Layout.returnLink (l : Layout) := link l.callPC (.bl l.off)

def Layout.check (l : Layout) (c : Code) : Bool :=
  c.instr l.callPC == some (.bl l.off) &&
  l.callPC + 4#32 + BitVec.ofInt 32 l.off == l.entry &&
  c.instr l.entry == some (.push l.pushMask l.width) &&
  c.instr l.exitPC == some (.pop l.popMask l.width) &&
  mode c l.exitPC == .restore l.returnLink &&
  regListIndices l.pushMask == l.saved ++ [Reg4.lr] &&
  regListIndices l.popMask == l.saved ++ [Reg4.pc] &&
  !l.saved.contains Reg4.pc && (mode c l.callPC == .single && mode c l.entry == .single)

def Layout.slot (l : Layout) (s : State) :=
  s.reg Reg4.sp + BitVec.ofNat 32 (4 * l.saved.length)

theorem Layout.savedLink {l : Layout} {c : Code} {P : Perm32} {call u v t : State}
    (ok : l.check c = true) (hpc : call.pc = l.callPC) (it : call.itState = 0)
    (enter : Step .base c P call u) (push : Step .base c P u v)
    (sp : t.reg Reg4.sp = v.reg Reg4.sp)
    (frame : read32 t.mem (l.slot v) = read32 v.mem (l.slot v)) :
    SavedLink t l.popMask l.returnLink := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨bl,dest⟩,hp⟩,_⟩,_⟩,ps⟩,pp⟩,hn⟩ := ok.1
  have hu : u.pc = l.entry ∧ u.reg Reg4.lr = l.returnLink ∧ u.itState = 0 := by
    cases enter with
    | exec _ hi _ he =>
      rw [hpc, bl] at hi
      cases Option.some.inj hi
      simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, noIT it,
        spWriteGuard, hpc, dest] at he
      obtain ⟨_, rfl⟩ := he
      simp [State.advanceIT, State.setPc, State.inITBlock, State.setReg, State.reg, it,
        hpc, Reg4.pc, Reg4.lr, returnLink, link, Instr.width]
  unfold SavedLink
  rw [sp,pp,← hu.2.1]
  cases push with
  | exec _ hi _ he =>
    rw [hu.1,hp] at hi
    cases Option.some.inj hi
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, noIT hu.2.2,
      spWriteGuard] at he
    obtain ⟨_,_,rfl⟩ := he
    simp [slot, State.advanceIT, State.setMem, State.setPc, State.setReg, State.reg,
      State.inITBlock, hu.2.2, Reg4.sp, Reg4.pc, ps] at frame ⊢
    exact paired (s := u) _ _ _ l.saved (by simpa using hn) _ frame


/-- Construct a real return segment from a matched call frame. The caller
only supplies stack restoration and preservation of the saved word. -/
theorem Layout.restore {l : Layout} {c : Code} {P : Perm32} {call u v t out : State}
    (ok : l.check c = true) (hpc : call.pc = l.callPC) (it : call.itState = 0)
    (enter : Step .base c P call u) (push : Step .base c P u v)
    (sp : t.reg Reg4.sp = v.reg Reg4.sp)
    (frame : read32 t.mem (l.slot v) = read32 v.mem (l.slot v))
    (pc : t.pc = l.exitPC) (clear : t.itState = 0) (pop : Step .base c P t out) :
    Segment c P t out (mode c t.pc) := by
  have saved := savedLink ok hpc it enter push sp frame
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  have ok := ok.1
  rw [pc, ok.1.1.1.2]
  exact .restore pop clear (pc.symm ▸ ok.1.1.1.1.2) saved

#print axioms Layout.restore

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
