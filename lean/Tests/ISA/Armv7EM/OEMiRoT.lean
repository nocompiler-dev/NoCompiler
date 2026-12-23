import NoCompiler.ISA.Armv7EM.Rel.Erasure
import Tests.ISA.Armv7EM.OEMiRoT.Steps

namespace NoCompiler.ISA.Armv7EM.OEMiRoT
set_option maxRecDepth 8000
set_option maxHeartbeats 400000

private def store (s : State) (a : Addr32) : State :=
  (s.setMem (writeLE s.mem a 0 4)).setReg 3 (a + 4)

private def compareEnd (s : State) (a : Addr32) : State :=
  let (v,c,o) := addWithCarry a (~~~0x30034000) true
  s.setNZCV v.msb (v == 0) c o

private theorem cmpZ (s : State) (a : Addr32) :
    (compareEnd s a).flagZ = decide (a = 0x30034000) := by
  simp [compareEnd, State.setNZCV, addWithCarry, BitVec.toNat_eq]
  rw [Bool.eq_iff_iff]
  simp [BitVec.toNat_eq, BitVec.toNat_ofNat]
  omega

private theorem iteration (s : State) (a : Addr32)
    (h1 : s.regs 1 = 0) (h2 : s.regs 2 = 0x30034000) (h3 : s.regs 3 = a)
    (ha : aligned32 a 4) {Q : State → Prop}
    (next : Run Q (atPc (compareEnd (store s a) (a + 4))
      (if a + 4 = 0x30034000 then 0x0c0004c6 else 0x0c0004be))) :
    Run Q (atPc s 0x0c0004be) := by
  refine advance (t := atPc (store s a) 0x0c0004c2) (.str .w 1 3 (.post 4) 4)
    ⟨by change 0x0c0004be ∈ suffixPCs; decide, .inl (by change (0x0c0004be : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0004be = _; decide +kernel) ?_ ?_ ?_
  · simp [InstrOk, access, atPc, State.inITBlock, Profile.allowsFeature, Instr.feature,
      Perm32.top_canWrite]
  · simp [exec, itIllegal, spWriteGuard, spWriteOk, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.reg,
      atPc, Reg4.pc, Reg4.sp, MemWidth.bytes, evalAddrMode, store, State.setMem, h1, h3, ha]
  refine advance (t := atPc (compareEnd (store s a) (a + 4)) 0x0c0004c4)
    (.cmpReg 3 2 .lsl 0 2) ⟨by change 0x0c0004c2 ∈ suffixPCs; decide, .inl (by change (0x0c0004c2 : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0004c2 = _; decide +kernel) ?_ ?_ ?_
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Instr.width, Profile.allowsFeature, Instr.feature,
      State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.reg, State.setNZCV,
      atPc, Reg4.pc, store, State.setMem, compareEnd, shiftC, h2]
  refine advance (.bCond 1 (-10) 2) ⟨by change 0x0c0004c4 ∈ suffixPCs; decide, .inl (by change (0x0c0004c4 : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c0004c4 = _; decide +kernel) ?_ ?_ next
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Instr.width, Profile.allowsFeature, Instr.feature,
      State.inITBlock, State.setPc, atPc, condHolds, cmpZ]
    split <;> simp_all

def Cleared (m : Addr32 → Byte) (n : Nat) :=
  ∀ x : Addr32, 0x30020000 ≤ x.toNat → x.toNat < n → m x = 0

private theorem extendClear (s : State) (a : Addr32) (ha : a.toNat < 0x30034000)
    (h : Cleared s.mem a.toNat) : Cleared (store s a).mem (a + 4).toNat := by
  intro x hx hx'
  simp [BitVec.toNat_add] at hx'
  change writeLE s.mem a 0 4 x = 0
  simp [writeLE]
  intros
  apply h x hx
  simp [BitVec.toNat_eq, BitVec.toNat_add] at *
  omega

private theorem keepLiterals (s : State) (a : Addr32)
    (lo : 0x30020000 ≤ a.toNat) (hi : a.toNat < 0x30034000)
    (h : Literals s.mem) : Literals (store s a).mem := by
  have same (p : Addr32) (hp : p.toNat ≤ 0x0c0004cc) :
      read32 (store s a).mem p = read32 s.mem p := by
    unfold read32
    apply congrArg
    apply readLE_congr
    intro i hi'
    apply writeLE_other
    simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Literals
  rw [same _ (by decide), same (0x0c0004cc) (by decide)]
  exact h

/-- The cursor is aligned and strictly below the end. Each iteration extends
the zero prefix, preserves both flash literals and consumes at least one byte
of the remaining distance bound. No unrolling is needed. -/
private theorem clearLoop (fuel : Nat) (s : State) (a : Addr32) (bound : 0x30034000 ≤ a.toNat + fuel)
    (h1 : s.regs 1 = 0) (h2 : s.regs 2 = 0x30034000) (h3 : s.regs 3 = a)
    (lo : 0x30020000 ≤ a.toNat) (hi : a.toNat < 0x30034000) (ha : aligned32 a 4)
    (hc : Cleared s.mem a.toNat) (hl : Literals s.mem) {Q : State → Prop}
    (next : ∀ t, Saved s t → Cleared t.mem 0x30034000 → Literals t.mem →
      Run Q (atPc t 0x0c0004c6)) : Run Q (atPc s 0x0c0004be) := by
  induction fuel generalizing s a with
  | zero => omega
  | succ fuel ih =>
    refine iteration s a h1 h2 h3 ha ?_
    have hc' := extendClear s a hi hc
    have hl' := keepLiterals s a lo hi hl
    let u := compareEnd (store s a) (a + 4)
    have hu : Saved s u := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have inc : (a + 4).toNat = a.toNat + 4 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change a.toNat + 4 < 4294967296; omega)]
      rfl
    unfold aligned32 at ha
    by_cases done : a + 4 = 0x30034000
    · rw [ite_eq_left done]
      rw [done] at hc'
      exact next u hu hc' hl'
    · rw [ite_eq_right done]
      have ne : (a + 4).toNat ≠ 0x30034000 := by
        intro he
        apply done
        apply BitVec.eq_of_toNat_eq
        exact he
      have bounds : 0x30034000 ≤ (a + 4).toNat + fuel ∧
          0x30020000 ≤ (a + 4).toNat ∧ (a + 4).toNat < 0x30034000 ∧ aligned32 (a + 4) 4 := by
        unfold aligned32
        rw [inc] at ne ⊢
        clear done inc
        omega
      have props : u.regs 1 = s.regs 1 ∧ u.regs 2 = s.regs 2 ∧ u.regs 3 = a + 4 ∧
          u.mem = (store s a).mem := by
        simp [u, compareEnd, State.setNZCV, store, State.setReg, State.setMem, Reg4.pc]
      generalize eu : compareEnd (store s a) (a + 4) = v
      change u = v at eu
      rw [eu] at props hu
      refine ih v (a + 4) bounds.1 (props.1.trans h1) (props.2.1.trans h2) props.2.2.1
        bounds.2.1 bounds.2.2.1 bounds.2.2.2 (props.2.2.2.symm ▸ hc') (props.2.2.2.symm ▸ hl') ?_
      rintro t ⟨h7,h8,h9,h10,h13,h14⟩
      rcases hu with ⟨a7,a8,a9,a10,a13,a14⟩
      exact next t ⟨h7.trans a7,h8.trans a8,h9.trans a9,h10.trans a10,h13.trans a13,h14.trans a14⟩

def Pass (s t : State) : Prop :=
  t = atPc t 0x0c000408 ∧ Cleared t.mem 0x30034000 ∧ Literals t.mem ∧
  t.regs 0 = s.regs 1 ∧ t.regs 1 = s.regs 2 ∧ t.regs 2 = s.regs 3 ∧
  t.regs 7 = s.regs 0 ∧ t.regs 13 = s.regs 13 ∧
  ∀ r : Reg4, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 7 → r ≠ 13 → r ≠ 15 → t.regs r = 0

theorem pass (s : State) (h : Literals s.mem) : Run (Pass s) (atPc s 0x0c0003dc) := by
  refine start s ?_
  apply init
  · exact h
  apply clearLoop (0x30034000 - 0x30020000) _ 0x30020000
  · decide
  · rfl
  · rfl
  · rfl
  · decide
  · decide
  · unfold aligned32; decide
  · intro x lo hi
    simp at hi
    omega
  · exact h
  intro t saved hc hl
  rcases saved with ⟨h7,h8,h9,h10,h13,h14⟩
  refine Core.Reach.mono ?_ (finish t h14)
  rintro u ⟨hp, hm, h0,h1,h2,h7',h13',hz⟩
  exact ⟨hp, hm ▸ hc, hm ▸ hl, h0.trans h8, h1.trans h9, h2.trans h10, h7'.trans h7,
    h13'.trans h13, hz⟩

-- The first BX re-enters the very same routine with the arguments shifted down.
private theorem reenter (s : State) (h : s.regs 7 = 0x0c0003dd) (hl : Literals s.mem) :
    Run (Pass s) (atPc s 0x0c000408) := by
  refine advance (.bx 7) ⟨by change 0x0c000408 ∈ suffixPCs; decide, .inr h⟩ rfl
    (by change image.instr 0x0c000408 = _; decide +kernel) ?_ ?_ (pass s hl)
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Profile.allowsFeature, Instr.feature, State.advanceIT,
      State.inITBlock, State.setPc, State.reg, atPc, Reg4.pc, h, bxWritePC]

/-- The first target is the Thumb pointer to this function. The second must
be different. We stop before executing the second BX, without entering RSS. -/
def Entry (s : State) : Prop :=
  s = atPc s 0x0c0003dc ∧ Literals s.mem ∧ s.regs 0 = 0x0c0003dd ∧ s.regs 1 ≠ 0x0c0003dd

def handoffReg (s : State) (r : Reg4) : Word32 :=
  if r = 0 then s.regs 2 else if r = 1 then s.regs 3 else
  if r = 7 then s.regs 1 else if r = 13 then s.regs 13 else 0

def Handoff (s t : State) : Prop :=
  t.pc = 0x0c000408 ∧ t.halted = false ∧ t.itState = 0 ∧
  Cleared t.mem 0x30034000 ∧ ∀ r : Reg4, r ≠ 15 → t.regs r = handoffReg s r

theorem zeroization (s : State) (h : Entry s) :
    Core.Exec (Step .base image Perm32.top) Inside (Handoff s) s := by
  obtain ⟨hp,hl,first,second⟩ := h
  unfold Core.Exec
  conv => rhs; rw [hp]
  refine Core.Reach.trans (pass s hl) ?_
  rintro u ⟨hu,_,lu,u0,u1,u2,u7,usp,uz⟩
  have again := reenter u (u7.trans first) lu
  rw [← hu] at again
  refine Core.Reach.mono ?_ again
  rintro v ⟨hv,hc,_,v0,v1,v2,v7,vsp,vz⟩
  have pc : v.pc = 0x0c000408 := congrArg State.pc hv
  refine ⟨?_, pc, congrArg State.halted hv, congrArg State.itState hv, hc, ?_⟩
  · rintro ⟨_, hne | he⟩
    · exact hne pc
    · exact second ((v7.trans u0).symm.trans he)
  intro r hr
  unfold handoffReg
  split
  · subst r; exact v0.trans u1
  split
  · subst r; exact v1.trans u2
  split
  · subst r; exact v7.trans u0
  split
  · subst r; exact vsp.trans usp
  by_cases h2 : r = 2
  · subst r
    exact v2.trans (uz 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact vz r (by assumption) (by assumption) h2 (by assumption) (by assumption) hr

/-- The RSS target, vector, MPU argument and SP are public. Entry fixes r0. -/
def Related (s t : State) : Prop :=
  Entry s ∧ Entry t ∧ s.regs 1 = t.regs 1 ∧ s.regs 2 = t.regs 2 ∧
  s.regs 3 = t.regs 3 ∧ s.regs 13 = t.regs 13

def observed : Erasure.Observation where
  reg r := r ≠ 15
  byte a := 0x30020000 ≤ a.toNat ∧ a.toNat < 0x30034000

theorem handoff_agree : ∀ s t u v, Related s t → Handoff s u → Handoff t v →
    observed.Agree u v := by
  rintro s t u v ⟨_,_,h1,h2,h3,hsp⟩ ⟨pu,_,_,mu,ru⟩ ⟨pv,_,_,mv,rv⟩
  refine ⟨pu.trans pv.symm, ?_, ?_⟩
  · intro r hr
    change r ≠ 15 at hr
    simp only [State.reg, show Reg4.pc = 15 from rfl, ite_eq_right hr, ru r hr,
      rv r hr, handoffReg, h1, h2, h3, hsp]
  · rintro a ⟨lo,hi⟩
    exact (mu a lo hi).trans (mv a lo hi).symm

theorem noninterference :
    Erasure.Noninterference (Step .base image Perm32.top) Inside Related observed := by
  exact Erasure.of_post zeroization (fun _ _ h => ⟨h.1,h.2.1⟩) handoff_agree

-- Regression against vacuous entry assumptions. Read the actual literal pool
-- from the proof image and start with distinct bytes at both ends of BL2.
def sample (secret : Byte) : State where
  pc := 0x0c0003dc
  regs r := if r = 0 then 0x0c0003dd else if r = 1 then 0x0bf90001 else
    if r = 4 then secret.zeroExtend 32 else 0
  flagN := false
  flagZ := false
  flagC := false
  flagV := false
  flagQ := false
  itState := 0
  mem a :=
    match image.fetch16 (a &&& 0xfffffffe) with
    | none => secret
    | some hw => BitVec.ofNat 8 (hw.toNat >>> (8 * (a.toNat % 2)))

theorem sample_entry (b : Byte) : Entry (sample b) := by
  refine ⟨rfl, ⟨?_, ?_⟩, rfl, ?_⟩
  · change read32 (sample 0).mem 0x0c0004c8 = _
    decide +kernel
  · change read32 (sample 0).mem 0x0c0004cc = _
    decide +kernel
  · change (0x0bf90001 : Word32) ≠ _
    decide

example : ∃ s t, Related s t ∧ s.regs 4 ≠ t.regs 4 ∧
    s.mem 0x30020000 ≠ t.mem 0x30020000 ∧ s.mem 0x30033fff ≠ t.mem 0x30033fff := by
  exact ⟨sample 0x55, sample 0xaa, ⟨sample_entry _, sample_entry _, rfl, rfl, rfl, rfl⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms zeroization
#print axioms noninterference

end NoCompiler.ISA.Armv7EM.OEMiRoT
