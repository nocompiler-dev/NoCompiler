import TableEquiv
namespace London.Tables
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000

theorem common {s : State} {pc : W} (h : s.pc = pc) (live : s.status = .Running) :
    start s pc = s ∧ s.setPC pc = s := by
  have eq : (fun j : BitVec 5 => if j = 8 then reg s 8 else if j = 9 then reg s 9 else
      if j = 10 then reg s 10 else if j = 12 then reg s 12 else if j = 15 then reg s 15 else
      if j = 23 then reg s 23 else if j = 25 then reg s 25 else if j = 27 then reg s 27
      else s.regs.read j) = s.regs.regs := by
    funext j
    repeat' first | split | subst j | rfl
  unfold start R State.setPC
  rw [eq,← h,← live]
  exact ⟨rfl,rfl⟩

-- Same input image of memory, as required by Rel.PartialEquiv.
def Narrow (s : State) :=
  s.mem.canRead (ptr s+0) 8 = true ∧ s.mem.canRead (ptr s+0) 4 = true ∧
  s.mem.read64 (ptr s+0) < 0x100000000

theorem output_partial {pc : W} (wherePC : pc = 0x225a9c ∨ pc = 0x225b34) (o : Rel.Obs) :
    Rel.PartialEquiv rust DT pc packed DT pc Narrow o := by
  intro s u v ⟨p,e,rl,rr,small⟩ hl hr
  obtain ⟨a,b⟩ := common p e.live
  change Rel.Run packed DT (s.setPC pc) v at hr
  rw [b] at hr
  have pair := output_total wherePC (l := s) (r := s) rl rr
  obtain ⟨rfl,rfl⟩ := pair.runs (by rw [a]; exact hl) (by rw [a]; exact hr)
  have fits : (Quad.low (s.mem.read64 (ptr s+0))).zeroExtend 64 = s.mem.read64 (ptr s+0) := by
    apply BitVec.eq_of_toNat_eq
    simp [Quad.low,BitVec.truncate,BitVec.zeroExtend]
    have lim : (s.mem.read64 (ptr s+0)).toNat < 4294967296 := small
    simp at lim
    rw [Nat.mod_eq_of_lt lim, Nat.mod_eq_of_lt (by omega)]
  rw [(read_parts _ _).1, fits]
  exact ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

-- This obligation applies to ANY exit, even after an allocator call.
theorem observed_word {s l r : State} {o : Rel.Obs} (eq : o.Eq s l r) (x : W)
    (outside : ∀ i : W, i < 8 → ¬ (Spec.stackRegion s o.zone).mem (x+i)) :
    l.mem.read64 x = r.mem.read64 x := by
  have byte (i : W) (h : i < 8) : l.mem.read8 (x+i) = r.mem.read8 (x+i) :=
    eq.2.2.2 _ (outside i h)
  unfold Memory.read64
  rw [byte 0#64 (by decide),byte 1#64 (by decide),byte 2#64 (by decide),byte 3#64 (by decide),
      byte 4#64 (by decide),byte 5#64 (by decide),byte 6#64 (by decide),byte 7#64 (by decide)]

-- A continuation must eliminate the difference at this slot or move it
-- outside the observation. No assumption that a deallocation does so.
theorem retained_source {s u v l r : State} {o : Rel.Obs}
    (h : Init s s) (nz : Quad.low (src s) ≠ 0)
    (hl : Rel.Run rust DT (start s 0x225850) u)
    (hr : Rel.Run packed DT (start s 0x225850) v)
    (left : l.mem.read64 (atSrc s (n s)) = u.mem.read64 (atSrc s (n s)))
    (right : r.mem.read64 (atSrc s (n s)) = v.mem.read64 (atSrc s (n s)))
    (outside : ∀ i : W, i < 8 → ¬ (Spec.stackRegion s o.zone).mem (atSrc s (n s)+i)) :
    ¬ o.Eq s l r := by
  intro obs
  obtain ⟨_,_,_,_,_,_,_,zero,_,packedWord⟩ := init_equiv h hl hr
  have bad := observed_word obs _ outside
  rw [left,right,zero,packedWord] at bad
  apply nz
  have hi := congrArg Prod.snd (Quad.unpack 0 (Quad.low (src s)))
  change Quad.high (Quad.pack 0 (Quad.low (src s))) = Quad.low (src s) at hi
  rw [← bad] at hi
  exact hi.symm

-- A local obstruction at the initialization exit, not a claim about later exits.
theorem init_obstruction {s : State} {o : Rel.Obs} {pre : State → Prop}
    (pc : s.pc = 0x225850) (entry : Rel.RelEntry DT DT s) (allowed : pre s)
    (h : Init s s) (nz : Quad.low (src s) ≠ 0)
    (outside : ∀ i : W, i < 8 → ¬ (Spec.stackRegion s o.zone).mem (atSrc s (n s)+i)) :
    ¬ Rel.PartialEquiv rust DT 0x225850 packed DT 0x225850 pre o := by
  intro equiv
  obtain ⟨a,b⟩ := common pc entry.live
  obtain ⟨l,hl,_⟩ := Core.Exec.run_exists (fun _ _ st => st) (init_total h).1
  obtain ⟨r,hr,_⟩ := Core.Exec.run_exists (fun _ _ st => st) (init_total h).2
  apply retained_source (l := l) (r := r) h nz hl hr rfl rfl outside
  rw [a] at hl hr
  exact equiv s l r ⟨pc,entry,allowed⟩ hl (by
    change Rel.Run packed DT (s.setPC 0x225850) r
    rw [b]
    exact hr)

#print axioms retained_source
#print axioms output_partial
#print axioms observed_word
#print axioms init_obstruction
end London.Tables
