import Tests.ISA.Armv7EM.OEMiRoT.IT

/-! Track register copies of SP plus an immediate through the dispatcher.
The ranges only propose facts. Every incoming edge has to establish them. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

structure Alias where
  start : Nat
  store : Nat
  reg : Reg4
  offset : Word32
  source : Option Reg4
  deriving DecidableEq

/-- Offsets in the H533 linked image. A missing source denotes STM of r0 and r1. -/
def ranges : List Alias :=
  [⟨0x83e4,0x83e6,3,40,none⟩, ⟨0x7a72,0x7a82,11,92,none⟩, ⟨0x7aee,0x7af6,7,148,none⟩, ⟨0x7b7a,0x7b82,8,204,none⟩,
   ⟨0x7be2,0x7be4,3,292,none⟩, ⟨0x7c02,0x7c08,2,252,none⟩, ⟨0x7c0e,0x7c12,3,260,none⟩,
   ⟨0x7c16,0x7c26,12,268,none⟩, ⟨0x7c3a,0x7c3c,2,276,none⟩, ⟨0x7c78,0x7c8e,7,308,none⟩,
   ⟨0x7c80,0x7c86,3,212,none⟩, ⟨0x7c96,0x7c9a,2,220,none⟩, ⟨0x7c98,0x7ca2,3,228,none⟩,
   ⟨0x7ca6,0x7cb4,12,236,none⟩, ⟨0x7cc8,0x7cca,2,244,none⟩, ⟨0x7dc6,0x7dc8,3,196,none⟩,
   ⟨0x7de4,0x7de6,2,156,none⟩, ⟨0x7dec,0x7df0,3,164,none⟩, ⟨0x7df4,0x7e02,14,172,none⟩,
   ⟨0x7e1a,0x7e1c,2,180,none⟩, ⟨0x81f2,0x81f4,3,140,none⟩, ⟨0x8212,0x8214,3,108,none⟩,
   ⟨0x821a,0x8220,7,116,none⟩, ⟨0x8224,0x8232,2,124,none⟩, ⟨0x824a,0x824c,2,132,none⟩,
   ⟨0x8344,0x834a,3,316,none⟩, ⟨0x8384,0x838e,4,16,none⟩,
   ⟨0x7b7a,0x7ba8,8,204,none⟩, ⟨0x7b7a,0x7bd2,8,204,none⟩, ⟨0x8384,0x83ac,4,16,none⟩,
   ⟨0x7bb0,0x7bb2,3,88,some 5⟩, ⟨0x7c58,0x7c5a,3,80,some 2⟩,
   ⟨0x7d56,0x7d58,3,72,some 2⟩, ⟨0x7d92,0x7d94,3,64,some 5⟩,
   ⟨0x7e50,0x7e52,3,56,some 2⟩, ⟨0x81bc,0x81be,3,40,some 2⟩,
   ⟨0x7bb0,0x7bfe,3,88,some 2⟩, ⟨0x7d92,0x7e46,3,64,some 2⟩,
   ⟨0x7a72,0x801a,11,92,none⟩, ⟨0x7a72,0x81b2,11,92,none⟩,
   ⟨0x7a72,0x81e2,11,92,none⟩, ⟨0x7a72,0x8352,11,92,none⟩]

def aliases (pc : Nat) := if pc < 0x0c007a68 then [] else ranges.filter fun a =>
  let x := pc - 0x0c000000
  -- The counter loops have discontiguous bodies. Values must hold on
  -- both the first iteration and the back edge. 0x839c is an abort.
  let loop := fun (head branch tail : Nat) => (head ≤ x && x ≤ head + 6) || (branch ≤ x && x ≤ tail)
  match a.store with
  | 0x7bfe => loop 0x7bb2 0x7bfa 0x7c00
  | 0x7c5a => loop 0x7c5a 0x7d34 0x7d38
  | 0x7d58 => loop 0x7d58 0x7d74 0x7d78
  | 0x7e46 => loop 0x7d94 0x7e42 0x7e48
  | 0x7e52 => loop 0x7e52 0x7ea4 0x7ea8
  | 0x81be => loop 0x81be 0x82bc 0x82c0
  | 0x801a | 0x81b2 | 0x81e2 | 0x8352 => a.start < x && x ≤ 0x8352
  | 0x7bd2 => (a.start < x && x ≤ a.store) || (0x7bfa ≤ x && x ≤ 0x7c00)
  | _ => a.start < x && x ≤ a.store && x != 0x839c

def storeAt (pc : Nat) := (aliases pc).find? fun a => a.store != 0x83e6 && pc == 0x0c000000 + a.store

def Alias.holds (a : Alias) (s : State) := s.regs a.reg = s.regs 13 + a.offset

def Aliases (s : State) := ∀ a ∈ aliases s.pc.toNat, a.holds s

def Alias.sets (a : Alias) : Instr → Bool
  | .addImm d n k false _ _ => d == a.reg && d != 15 && n == 13 && k == a.offset
  | _ => false

def aliasEdge (c : Code) (pc : Addr32) (dst : Nat) : Bool :=
  (aliases dst).all fun a =>
    (mode c pc == .single || (mode c pc == .helper && preservedRegs.contains a.reg && a.reg != 10)) &&
    (c.instr pc).any fun i => steady i &&
      ((expectedIT pc.toNat == 0 && a.sets i) || ((aliases pc.toNat).contains a && keeps a.reg i))

def Alias.operation (a : Alias) : Instr :=
  match a.source with
  | some r => .str .w r a.reg (.off 0) 2
  | none => .stm a.reg 3 false 4

def Alias.size (a : Alias) : Nat := if a.source.isSome then 4 else 8

def storeOK (c : Code) (pc : Addr32) : Bool :=
  (storeAt pc.toNat).all fun a => c.instr pc == some a.operation

private theorem established {s t : State} {i : Instr} {a : Alias}
    (ok : a.sets i = true) (it : s.itState = 0)
    (he : exec .base i s = some t) : t.regs a.reg = s.regs 13 + a.offset := by
  unfold Alias.sets at ok
  split at ok
  case h_2 => contradiction
  simp at ok
  obtain ⟨⟨⟨rfl,ne⟩,rfl⟩,rfl⟩ := ok
  simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,noIT it,Reg4.pc,ne] at he
  obtain ⟨_,rfl⟩ := he
  simp [State.setReg,State.advanceIT,State.setPc,State.inITBlock,it,Reg4.pc,ne,State.reg]
  apply BitVec.eq_of_toNat_eq
  simp [addWithCarry, BitVec.toNat_add]

private theorem transferAlias {s t : State} {c : Code} {P : Perm32} {a : Alias}
    (prior : Aliases s) (it : s.itState = expectedIT s.pc.toNat) (step : Step .base c P s t)
    (check : (c.instr s.pc).any (fun i => steady i &&
      ((expectedIT s.pc.toNat == 0 && a.sets i) || ((aliases s.pc.toNat).contains a && keeps a.reg i))) = true) :
    a.holds t := by
  cases step with
  | exec _ hi _ he =>
    simp [hi] at check
    unfold Alias.holds
    rw [steady_sound check.1 he]
    rcases check.2 with set | ⟨mem,keep⟩
    · exact established set.2 (it.trans set.1) he
    · exact (keeps_sound keep he).trans (prior a mem)

theorem Aliases.advance {s t : State} {c : Code} {P : Perm32}
    (prior : Aliases s) (it : s.itState = expectedIT s.pc.toNat)
    (step : Segment c P s t (mode c s.pc)) (check : aliasEdge c s.pc t.pc.toNat = true) :
    Aliases t := by
  intro a ha
  have h := List.all_eq_true.mp check a ha
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,bne_iff_ne] at h
  obtain ⟨kind,ok⟩ := h
  rcases kind with single | ⟨⟨helper,reg⟩,ne⟩
  · rw [single] at step
    cases step with
    | single run _ => exact transferAlias prior it run ok
  · rw [helper] at step
    cases step with
    | @helper u run _ ret =>
      have mid := transferAlias (a := a) prior it run ok
      have npc : a.reg ≠ Reg4.pc := fun e => (by decide : Reg4.pc ∉ preservedRegs) (e ▸ reg)
      have same := ret.sound.preserved a.reg reg ne
      have sp := ret.sound.preserved Reg4.sp (by decide) (by decide)
      simp only [State.reg,npc,↓reduceIte] at same
      change t.regs 13 = u.regs 13 at sp
      unfold Alias.holds
      rw [same,sp]
      exact mid

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
