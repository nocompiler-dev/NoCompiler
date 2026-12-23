import Tests.ISA.Armv7EM.OEMiRoT.Provenance
import Tests.ISA.Armv7EM.OEMiRoT.StackEffect

/-! Check ITSTATE at each dispatcher instruction against every incoming edge. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

def expectedIT : Nat → BitVec 8
  | 0x0c007b54 | 0x0c007e86 => 4
  | 0x0c0002f2 | 0x0c007b56 | 0x0c007d12 | 0x0c007e88 | 0x0c007eb6 | 0x0c008076
  | 0x0c00808c | 0x0c008286 => 8
  | 0x0c007eb4 | 0x0c008074 | 0x0c00808a | 0x0c008284 => 0x14
  | 0x0c007f1e => 0x8c
  | 0x0c007f20 => 0x98
  | 0x0c007f96 => 0x18
  | _ => 0

def advanceBits (b : BitVec 8) :=
  if (b.toNat &&& 0xF) != 0 then State.itAdvance b else b

def nextIT (b : BitVec 8) : Instr → BitVec 8
  | .it cond mask => cond ++ mask
  | .bCond .. | .cbz .. => b
  | _ => advanceBits b

private theorem adv (s : State) : s.advanceIT.itState = advanceBits s.itState := by
  unfold State.advanceIT State.inITBlock advanceBits
  split <;> rfl

private theorem put (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).itState = s.itState := by
  unfold State.setReg; split <;> rfl

private theorem load (s : State) (m : Addr32 → Byte) (a : Addr32) (rs : List Reg4) :
    (loadRegs s m a rs).1.itState = s.itState := by
  induction rs generalizing s a with
  | nil => rfl
  | cons r rs ih =>
    simp only [loadRegs]
    split <;> simp [ih, put]

private theorem advLive (s : State) : s.advanceIT.halted = s.halted := by
  unfold State.advanceIT; split <;> rfl

private theorem putLive (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).halted = s.halted := by
  unfold State.setReg; split <;> rfl

private theorem loadLive (s : State) (m : Addr32 → Byte) (a : Addr32) (rs : List Reg4) :
    (loadRegs s m a rs).1.halted = s.halted := by
  induction rs generalizing s a with
  | nil => rfl
  | cons r rs ih =>
    simp only [loadRegs]
    split <;> simp [ih, putLive]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem exec_it {s t : State} {i : Instr} (he : exec .base i s = some t) :
    t.itState = nextIT s.itState i ∧ t.halted = s.halted := by
  cases hf : Profile.base.allowsFeature i.feature
  · simp [exec,hf] at he
  cases hil : itIllegal i s
  case true => simp [exec,hf,hil] at he
  unfold exec at he
  cases skip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV)
  case true =>
    simp only [hf, hil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, skip] at he
    cases he
    have inside := (Bool.and_eq_true_iff.mp skip).1
    cases i <;> simp [nextIT,adv,advLive,State.setPc] <;> simp [itIllegal,inside] at hil
  cases hg : spWriteGuard i s
  · simp [hf,hil,skip,hg] at he
  simp only [hf,hil,skip,hg,Bool.not_true,Bool.false_eq_true,↓reduceIte] at he
  cases i
  all_goals
    try dsimp only at he
    repeat' split at he
    all_goals
      try obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
      try cases he
      all_goals simp [nextIT,adv,advLive,putLive,loadLive,State.setPc,State.setMem,State.setNZC,State.setNZCV,put,load,
        State.setQ]
      all_goals split <;> simp [put,putLive]

def controlOK (c : Code) (pc : Addr32) (dst : Nat) : Bool :=
  let b := expectedIT pc.toNat
  let out := expectedIT dst
  match mode c pc with
  | .single => (c.instr pc).any fun i =>
    (b == 0 || (steady i && !i.isBranch && (need dst).isEmpty)) && nextIT b i == out
  | .restore _ => b == 0 && out == 0
  | .helper | .platform _ => b == 0 && out == 0

theorem stepIT {c : Code} {P : Perm32} {s t : State} {i : Instr}
    (run : Step .base c P s t) (hi : c.instr s.pc = some i) :
    t.itState = nextIT s.itState i := by
  cases run with
  | exec _ h _ he =>
    cases Option.some.inj (hi.symm.trans h)
    exact (exec_it he).1

/-- The source check is needed before the successor is known. -/
def ready (c : Code) (pc : Addr32) : Bool :=
  expectedIT pc.toNat == 0 || (mode c pc == .single &&
    (c.instr pc).any (fun i => steady i && !i.isBranch))

theorem ready_clear {c : Code} {s : State} (inv : s.itState = expectedIT s.pc.toNat)
    (ok : ready c s.pc = true) (h : s.itState ≠ 0) :
    mode c s.pc = .single ∧ ∀ i, c.instr s.pc = some i → steady i = true ∧ i.isBranch = false := by
  simp [ready, ← inv] at ok
  have ok := ok.resolve_left h
  refine ⟨ok.1,?_⟩
  intro i hi
  simpa [hi] using ok.2

structure Boundary (p : PublicData) (m : Mode) (s t : State) : Prop where
  source : Sources p s
  platform : ∀ n, m = .platform n → Preserved s t
  slot : (m = .helper ∨ (∃ n, m = .platform n)) → Fact.slot ∈ need t.pc.toNat →
    read32 t.mem vectorSlot = read32 s.mem vectorSlot
  clear : ∀ n, m = .platform n → t.itState = 0
  live : ∀ n, m = .platform n → t.halted = false

theorem Boundary.running {p : PublicData} {s t : State} {c : Code} {P : Perm32} {m : Mode}
    (context : Boundary p m s t) (run : Segment c P s t m) : t.halted = false := by
  cases run with
  | single step _ | restore step _ _ _ =>
    cases step with
    | exec live _ _ he => exact (exec_it he).2.trans live
  | helper _ _ ret => exact ret.sound.live
  | platform => exact context.live _ rfl

theorem Boundary.advance {p : PublicData} {s t : State} {c : Code} {P : Perm32}
    (inv : s.itState = expectedIT s.pc.toNat)
    (context : Boundary p (mode c s.pc) s t)
    (run : Segment c P s t (mode c s.pc))
    (ok : controlOK c s.pc t.pc.toNat = true) :
    Local p (mode c s.pc) s t ∧ t.itState = expectedIT t.pc.toNat := by
  suffices h : (need t.pc.toNat ≠ [] → s.itState = 0) ∧ t.itState = expectedIT t.pc.toNat from
    ⟨⟨context.source,h.1,context.platform,context.slot⟩,h.2⟩
  unfold controlOK at ok
  generalize mode c s.pc = m at ok context run
  cases run with
  | single step _ =>
    cases step with
    | exec _ hi _ he =>
      simp [hi, ← inv] at ok
      refine ⟨?_,(exec_it he).1.trans ok.2⟩
      intro ne
      exact ok.1.resolve_right (fun h => ne h.2)
  | restore step clear pop _ =>
    simp at ok
    rw [stepIT step pop,clear]
    exact ⟨fun _ => rfl,ok.2.symm⟩
  | helper _ _ ret =>
    simp at ok
    exact ⟨fun _ => inv.trans ok.1,ret.sound.clear.trans ok.2.symm⟩
  | platform =>
    simp at ok
    exact ⟨fun _ => inv.trans ok.1,(context.clear _ rfl).trans ok.2.symm⟩

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
