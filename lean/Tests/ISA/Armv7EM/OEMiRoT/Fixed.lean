import Tests.ISA.Armv7EM.OEMiRoT.IT

/-! Fixed register values from the linked pool. The startup sequence sets
SP from a nonzero word, so the conditional fallback load must be skipped. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

abbrev initialSP : Word32 := 0x300258f8

inductive Anchor where
  | crt | compared | predicated | selected | initial | global | peripheral | arg | context
  deriving DecidableEq

def anchor (pc : Nat) : Option Anchor :=
  match pc with
  | 0x0c0002ee => some .crt
  | 0x0c0002f0 => some .compared
  | 0x0c0002f2 => some .predicated
  | 0x0c0002f4 => some .selected
  | 0x0c0002f6 => some .initial
  | 0x0c00081a | 0x0c00081c => some .global
  | 0x0c000858 | 0x0c00085c | 0x0c000860 | 0x0c000862 | 0x0c000866 => some .peripheral
  | 0x0c0083ca | 0x0c0083cc | 0x0c007a68 | 0x0c007a6c => some .arg
  | _ => if 0x0c007a6e ≤ pc && pc ≤ 0x0c008368 then some .context else none

def Anchor.reg : Anchor → Reg4
  | .arg => 1
  | .context => 4
  | .initial => 13
  | _ => 3

def Anchor.val : Anchor → Word32
  | .global => 0x30020000
  | .peripheral => 0x54020c00
  | .arg | .context => 0x300234b4
  | _ => initialSP

def Anchor.holds (a : Anchor) (s : State) : Prop :=
  s.regs a.reg = a.val ∧ (a = .compared ∨ a = .predicated → s.flagZ = false)

def Fixed (s : State) := ∀ a, anchor s.pc.toNat = some a → a.holds s

def Anchor.sets (pc : Addr32) (i : Instr) : Anchor → Bool
  | .crt => pc == 0x0c0002ec && i == .ldrLit .w false 3 92 2
  | .compared => pc == 0x0c0002ee && i == .cmpImm 3 0 2
  | .predicated => pc == 0x0c0002f0 && i == .it 0 8
  | .selected => pc == 0x0c0002f2 && i == .ldrLit .w false 3 76 2
  | .initial => pc == 0x0c0002f4 && i == .movReg 13 3 false 2
  | .global => pc == 0x0c000818 && i == .ldrLit .w false 3 148 2
  | .peripheral => pc == 0x0c000856 && i == .ldrLit .w false 3 100 2
  | .arg => pc == 0x0c0083c8 && i == .ldrLit .w false 1 84 2
  | .context => pc == 0x0c007a6c && i == .movReg 4 1 false 2

def Anchor.carry (a : Anchor) (pc : Addr32) (i : Instr) :=
  anchor pc.toNat == some a && a != .compared && a != .predicated && keeps a.reg i

def anchorEdge (c : Code) (pc : Addr32) (dst : Nat) : Bool :=
  (anchor dst).all fun a =>
    (c.instr pc).any fun i =>
      match mode c pc with
      | .single => a.sets pc i || a.carry pc i
      | .helper => a == .context && a.carry pc i
      | _ => false

private theorem retain {s t : State} {a : Anchor} {i : Instr} (prior : Fixed s)
    (h : a.carry s.pc i = true) (he : exec .base i s = some t) : a.holds t := by
  simp [Anchor.carry] at h
  exact ⟨(keeps_sound h.2 he).trans (prior a h.1.1.1).1,
    fun x => False.elim (x.elim h.1.1.2 h.1.2)⟩

set_option maxHeartbeats 1800000 in
private theorem establish {s t : State} {a : Anchor} {i : Instr} {elf : Image}
    (prior : Fixed s) (it : s.itState = expectedIT s.pc.toNat)
    (init : LoadedPool elf s) (poolOK' : poolOK elf = true)
    (h : a.sets s.pc i = true) (he : exec .base i s = some t) : a.holds t := by
  unfold Fixed at prior
  cases a <;> simp only [Anchor.sets, Bool.and_eq_true, beq_iff_eq] at h <;>
    obtain ⟨pc,rfl⟩ := h <;> rw [pc] at it prior
  case crt | global | peripheral | arg =>
    refine ⟨?_,by simp⟩
    simp only [Anchor.reg,Anchor.val]
    rw [literalReg (by decide) it he,pc]
    exact init.word poolOK' _ _ (by decide +kernel)
  case compared =>
    change s.itState = 0 at it
    have val : s.regs 3 = initialSP := (prior .crt (by decide)).1
    simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,noIT (show s.itState = 0 from it),
      spWriteGuard] at he
    subst t
    simp [Anchor.holds,Anchor.reg,Anchor.val,State.advanceIT,State.setPc,State.inITBlock,
      State.setNZCV,State.reg,Reg4.pc,val,it]
    <;> decide
  case predicated =>
    obtain ⟨reg,z⟩ := prior .compared (by decide)
    simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,noIT (show s.itState = 0 from it),
      spWriteGuard] at he
    subst t
    exact ⟨reg,fun _ => z (.inl rfl)⟩
  case selected =>
    obtain ⟨reg,z⟩ := prior .predicated (by decide)
    change s.itState = 8 at it
    simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,State.inITBlock,State.currentCond,
      condHolds, it,z (.inr rfl)] at he
    obtain ⟨_,rfl⟩ := he
    refine ⟨?_,by simp⟩
    simpa [State.advanceIT,State.setPc,State.inITBlock,it,Anchor.reg,Anchor.val] using reg
  case initial | context =>
    change s.itState = 0 at it
    first | have val : s.regs 3 = initialSP := (prior .selected (by decide)).1
          | have val : s.regs 1 = 0x300234b4 := (prior .arg (by decide)).1
    simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,noIT (show s.itState = 0 from it),
      spWriteGuard,spWriteOk,Reg4.pc,Reg4.sp,State.reg,val] at he
    try obtain ⟨_,rfl⟩ := he
    try subst t
    simp [Anchor.holds,Anchor.reg,Anchor.val,State.advanceIT,State.setPc,State.inITBlock,
      State.setReg,Reg4.pc,it]

theorem Fixed.advance {s t : State} {c : Code} {P : Perm32} {elf : Image}
    (prior : Fixed s) (it : s.itState = expectedIT s.pc.toNat)
    (init : LoadedPool elf s) (poolOK' : poolOK elf = true)
    (run : Segment c P s t (mode c s.pc)) (ok : anchorEdge c s.pc t.pc.toNat = true) : Fixed t := by
  intro a ha
  simp only [anchorEdge,ha,Option.all_some] at ok
  generalize mode c s.pc = m at run ok
  cases run with
  | single step _ =>
    cases step with
    | exec _ hi _ he =>
      simp [hi] at ok
      exact ok.elim (fun h => establish prior it init poolOK' h he) (fun h => retain prior h he)
  | helper step _ ret =>
    cases step with
    | exec _ hi _ he =>
      simp [hi] at ok
      obtain ⟨rfl,h⟩ := ok
      exact ⟨(ret.sound.preserved 4 (by decide) (by decide)).trans (retain prior h he).1,by simp⟩
  | restore | platform => cases h : c.instr s.pc <;> simp [h] at ok

/-- Stack depths relative to the CRT top. Both saved links are active
inside context_boot_go, where the total depth is 256 + 64 + 440. -/
def spAt (pc : Nat) : Option Word32 :=
  if 0x0c0002f6 ≤ pc && pc < 0x0c00033a then some initialSP
  else if 0x0c0051a4 ≤ pc && pc < 0x0c005486 then
    some (initialSP - (if pc == 0x0c0051a4 then 0 else if pc ≤ 0x0c0051aa then 28 else 256))
  else if 0x0c0007e0 ≤ pc && pc ≤ 0x0c0008a2 then
    some (initialSP - (if pc == 0x0c0007e0 then 256 else
      if pc == 0x0c0007e2 || pc == 0x0c0008a2 then 268 else 304))
  else if 0x0c00837c ≤ pc && pc < 0x0c008412 then
    some (initialSP - (if pc == 0x0c00837c then 256 else
      if pc ≤ 0x0c008382 || pc == 0x0c008408 then 280 else 320))
  else if 0x0c007a68 ≤ pc && pc ≤ 0x0c008368 then
    some (initialSP - (if pc == 0x0c007a68 then 320 else
      if pc ≤ 0x0c007a6e || pc == 0x0c008368 then 356 else 760))
  else none

def StackAt (s : State) := ∀ v, spAt s.pc.toNat = some v → s.regs 13 = v

def fixedStore (pc : Nat) : Instr → Option Region32
  | .str size _ rn (.off off) _ => do
      let a ← anchor pc
      let sp ← spAt pc
      if a.reg == rn && rn != 15 then
        return ⟨a.val + BitVec.ofInt 32 off - sp, size.bytes⟩
      else none
  | _ => none

theorem fixedStore.sound {s : State} {size : MemWidth} {rt rn : Reg4} {off : Int} {n : Nat}
    {w : Region32} (facts : Fixed s) (stack : StackAt s)
    (ok : fixedStore s.pc.toNat (.str size rt rn (.off off) n) = some w) :
    s.reg rn + BitVec.ofInt 32 off = s.regs 13 + w.base ∧ size.bytes = w.size := by
  cases ha : anchor s.pc.toNat with
  | none => simp [fixedStore,ha] at ok
  | some a =>
    cases hs : spAt s.pc.toNat with
    | none => simp [fixedStore,ha,hs] at ok
    | some sp =>
      simp [fixedStore,ha,hs] at ok
      obtain ⟨⟨rfl,ne⟩,rfl⟩ := ok
      simp [State.reg, show a.reg ≠ Reg4.pc from ne, (facts a ha).1,stack _ hs]
      <;> bv_omega

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
