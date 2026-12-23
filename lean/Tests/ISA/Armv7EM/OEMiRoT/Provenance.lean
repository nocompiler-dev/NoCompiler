import Tests.ISA.Armv7EM.OEMiRoT.Effects
import Tests.ISA.Armv7EM.OEMiRoT.Decisions

/-! Check an invariant backwards from the two caller blocks. The annotations
are untrusted. Every edge must establish every fact requested at its destination. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

abbrev appVector : Word32 := 0x0c018400

structure PublicData where
  table : Word32
  rss : Word32
  z : Decisions
  operands : Option (Word32 × Word32)

def PublicData.vector (p : PublicData) : Word32 :=
  match p.operands with
  | none => appVector
  | some (x,y) => x + y

/-- The release policy is an explicit parameter. These are reads at the
source sites, before the values have been copied to the final arguments. -/
structure Sources (p : PublicData) (s : State) : Prop where
  branch : ∀ k, gate s.pc.toNat = some k → p.z.getLsbD k = s.flagZ
  fixed : s.pc = 0x0c005404 → p.operands = none
  computed : s.pc = 0x0c005482 → p.operands = some (s.regs 0,s.regs 3)
  table : s.pc = 0x0c000412 ∨ s.pc = 0x0c00061a → read32 s.mem 0x3002000c = p.table
  loader : s.pc = 0x0c000414 → read32 s.mem (p.table + 24) = p.rss
  quit : s.pc = 0x0c00061c → read32 s.mem (p.table + 20) = p.rss

inductive Fact where
  | vector | globalPtr | table | loaderRSS | quitRSS | argument | slotPtr | scratch | slot
  deriving DecidableEq, Repr

def Fact.reg : Fact → Option Reg4
  | .vector => some 0
  | .globalPtr | .table => some 3
  | .loaderRSS | .argument => some 6
  | .quitRSS => some 9
  | .slotPtr => some 8
  | .scratch => some 7
  | .slot => none

def Fact.value (p : PublicData) : Fact → Word32
  | .globalPtr => 0x3002000c
  | .table => p.table
  | .loaderRSS | .quitRSS => p.rss
  | .vector | .argument | .slot => p.vector
  | .slotPtr => vectorSlot
  | .scratch => 0x30020000

def Fact.Holds (p : PublicData) (s : State) (f : Fact) : Prop :=
  (match f.reg with
   | some r => s.regs r
   | none => read32 s.mem vectorSlot) = f.value p

def need (pc : Nat) : List Fact := Id.run do
  if pc == 0x0c000592 then return []
  let mut fs := []
  if [0x0c005484,0x0c005406,0x0c000518,0x0c00051a,0x0c00051c].contains pc then fs := .vector :: fs
  if [0x0c000410,0x0c000412,0x0c00061a].contains pc then fs := .globalPtr :: fs
  if pc == 0x0c000414 || pc == 0x0c00061c then fs := .table :: fs
  if 0x0c000416 ≤ pc && pc ≤ loader then fs := .loaderRSS :: fs
  if 0x0c000620 ≤ pc && pc ≤ quit then fs := .quitRSS :: fs
  if (0x0c00051e ≤ pc && pc ≤ 0x0c00065a) || (0x0c000682 ≤ pc && pc < 0x0c000688) then
    fs := .argument :: fs
  if 0x0c00063c ≤ pc && pc ≤ 0x0c000662 then fs := .scratch :: fs
  if 0x0c000658 ≤ pc && pc ≤ quit then fs := .slotPtr :: fs
  if 0x0c00065e ≤ pc && pc ≤ quit then fs := .slot :: fs
  return fs

def Inv (p : PublicData) (s : State) := ∀ f ∈ need s.pc.toNat, f.Holds p s

def sets (pc : Addr32) (i : Instr) : Fact → Bool
  | .globalPtr => (pc == 0x0c00040e && i == .ldrLit .w false 3 64 2) ||
      (pc == 0x0c000618 && i == .ldrLit .w false 3 124 2)
  | .table => (pc == 0x0c000412 || pc == 0x0c00061a) && i == .ldr .w false 3 3 (.off 0) 2
  | .loaderRSS => pc == 0x0c000414 && i == .ldr .w false 6 3 (.off 24) 2
  | .quitRSS => pc == 0x0c00061c && i == .ldr .w false 9 3 (.off 20) 4
  | .vector => (pc == 0x0c005404 && i == .ldrLit .w false 0 76 2) ||
      (pc == 0x0c005482 && i == .addReg 0 0 3 .lsl 0 false false 2)
  | .argument => pc == 0x0c00051c && i == .movReg 6 0 false 2
  | .slotPtr => pc == 0x0c000654 && i == .ldrLit .w false 8 104 4
  | .scratch => pc == 0x0c00063a && i == .ldrLit .w false 7 112 2
  | .slot => (pc == 0x0c00065a && i == .str .w 6 8 (.off 0) 4) ||
      (pc == 0x0c000662 && i == .str .w 3 7 (.off 0) 2)

theorem literalReg {d : Reg4} {off : Int} {width : Nat} {s t : State}
    (hd : d ≠ 15) (it : s.itState = 0)
    (he : exec .base (.ldrLit .w false d off width) s = some t) :
    t.regs d = read32 s.mem (alignDown4 (s.pc + 4) + BitVec.ofInt 32 off) := by
  simp [exec, itIllegal, Profile.allowsFeature, Instr.feature, noIT it,
    show Reg4.pc = 15 from rfl, hd] at he
  obtain ⟨_,_,rfl⟩ := he
  simp [State.advanceIT, State.setPc, State.setReg, State.inITBlock, it,
    show Reg4.pc = 15 from rfl, hd, loadMemVal]

private theorem loadReg {d : Reg4} {off : Int} {width : Nat} {s t : State}
    (hd : d ≠ 15) (it : s.itState = 0)
    (he : exec .base (.ldr .w false d 3 (.off off) width) s = some t) :
    t.regs d = read32 s.mem (s.regs 3 + BitVec.ofInt 32 off) := by
  simp [exec, itIllegal, Profile.allowsFeature, Instr.feature, noIT it, evalAddrMode,
    show Reg4.pc = 15 from rfl, hd] at he
  obtain ⟨_,_,rfl⟩ := he
  simp [State.advanceIT, State.setPc, State.setReg, State.inITBlock, State.reg, it,
    show Reg4.pc = 15 from rfl, hd, loadMemVal]

private theorem known {p : PublicData} {s : State} (inv : Inv p s) (f : Fact)
    {a : Addr32} (pc : s.pc = a) (h : f ∈ need a.toNat) : f.Holds p s :=
  inv f (pc.symm ▸ h)

set_option maxHeartbeats 2000000 in
theorem sets_sound {elf : Image} {p : PublicData} {s t : State} {i : Instr} {f : Fact}
    (loaded : LoadedPool elf s) (ok : poolOK elf = true) (inv : Inv p s)
    (src : Sources p s) (it : s.itState = 0) (h : sets s.pc i f = true)
    (he : exec .base i s = some t) : f.Holds p t := by
  cases f <;> simp only [sets, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  case globalPtr =>
    rcases h with (⟨pc,rfl⟩ | ⟨pc,rfl⟩)
    · change t.regs 3 = _
      rw [literalReg (by decide) it he, pc]
      exact loaded.word ok 0x0c000450 0x3002000c (by decide)
    · change t.regs 3 = _
      rw [literalReg (by decide) it he, pc]
      exact loaded.word ok 0x0c000698 0x3002000c (by decide)
  case table =>
    obtain ⟨pc,rfl⟩ := h
    have ptr : s.regs 3 = 0x3002000c := by
      rcases pc with ha | ha <;> exact known inv .globalPtr ha (by decide)
    change t.regs 3 = _
    rw [loadReg (by decide) it he, ptr]
    exact src.table pc
  case loaderRSS =>
    obtain ⟨pc,rfl⟩ := h
    have ptr : s.regs 3 = p.table := known inv .table pc (by decide)
    change t.regs 6 = _
    rw [loadReg (by decide) it he, ptr]
    exact src.loader pc
  case quitRSS =>
    obtain ⟨pc,rfl⟩ := h
    have ptr : s.regs 3 = p.table := known inv .table pc (by decide)
    change t.regs 9 = _
    rw [loadReg (by decide) it he, ptr]
    exact src.quit pc
  case vector =>
    change t.regs 0 = p.vector
    rcases h with (⟨pc,rfl⟩ | ⟨pc,rfl⟩)
    · rw [literalReg (by decide) it he, pc, PublicData.vector, src.fixed pc]
      exact loaded.word ok 0x0c005454 appVector (by decide)
    · rw [PublicData.vector, src.computed pc]
      simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,noIT it,
        spWriteGuard,spWriteOk,Reg4.sp,Reg4.pc] at he
      subst t
      apply BitVec.eq_of_toNat_eq
      simp [State.advanceIT, State.setPc, State.setReg, State.reg, Reg4.pc, State.inITBlock,
        it,addWithCarry,shiftC,BitVec.toNat_add]
  case argument =>
    obtain ⟨pc,rfl⟩ := h
    have vec : s.regs 0 = p.vector := known inv .vector pc (by decide)
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, noIT it,
      spWriteGuard, spWriteOk, Reg4.sp, Reg4.pc] at he
    subst t
    simp [Fact.Holds, Fact.reg, Fact.value, State.advanceIT, State.setReg, State.setPc,
      State.reg, Reg4.pc, State.inITBlock, it, vec]
  case slotPtr =>
    obtain ⟨pc,rfl⟩ := h
    change t.regs 8 = _
    rw [literalReg (by decide) it he, pc]
    exact loaded.word ok 0x0c0006c0 vectorSlot (by decide)
  case scratch =>
    obtain ⟨pc,rfl⟩ := h
    change t.regs 7 = _
    rw [literalReg (by decide) it he, pc]
    exact loaded.word ok 0x0c0006ac 0x30020000 (by decide)
  case slot =>
    change read32 t.mem vectorSlot = p.vector
    rcases h with (⟨pc,rfl⟩ | ⟨pc,rfl⟩)
    · have ptr : s.regs 8 = vectorSlot := known inv .slotPtr pc (by decide)
      have val : s.regs 6 = p.vector := known inv .argument pc (by decide)
      rw [storeWord (by decide) (by decide) it he, ptr, val, readBack]
    · have ptr : s.regs 7 = 0x30020000 := known inv .scratch pc (by decide)
      rw [storeWord (by decide) (by decide) it he, ptr, otherWord]
      exact known inv .slot pc (by decide)

def untouched (f : Fact) (i : Instr) : Bool :=
  match f.reg with
  | some r => keeps r i
  | none => noStore i

def survives (f : Fact) : Bool :=
  match f.reg with
  | some r => preservedRegs.contains r && r != 10
  | none => true

def transfer (c : Code) (pc : Addr32) (f : Fact) : Bool :=
  let prior := (need pc.toNat).contains f
  match mode c pc with
  | .single => (c.instr pc).any fun i => sets pc i f || (prior && untouched f i)
  | .helper => prior && survives f && (c.instr pc).any (untouched f)
  | .platform _ => prior && survives f
  | .restore _ => false

def dataCheck (elf : Image) (c : Code) (addr : Nat) : Bool :=
  match flow elf addr with
  | .edges dst => dst.all fun b => (need b).all (transfer c (BitVec.ofNat 32 addr))
  | _ => true

def checked (elf : Image) (pcs : List Nat) :=
  certified elf pcs && pcs.all (dataCheck elf (linked elf))

private theorem carry {f : Fact} {p : PublicData} {s t : State} {i : Instr}
    (prev : f.Holds p s) (ok : untouched f i = true) (it : s.itState = 0)
    (he : exec .base i s = some t) : f.Holds p t := by
  unfold Fact.Holds at prev ⊢
  unfold untouched at ok
  cases hf : f.reg with
  | none =>
    rw [hf] at ok prev
    rw [noStore_sound ok it he]
    exact prev
  | some r =>
    rw [hf] at ok prev
    exact (keeps_sound ok he).trans prev

private theorem throughCall {f : Fact} {p : PublicData} {u t : State}
    (prev : f.Holds p u) (ok : survives f = true) (saved : Stable u t)
    (mem : f.reg = none → read32 t.mem vectorSlot = read32 u.mem vectorSlot) :
    f.Holds p t := by
  unfold Fact.Holds at prev ⊢
  unfold survives at ok
  cases hf : f.reg with
  | none =>
    rw [hf] at prev
    rw [mem hf]
    exact prev
  | some r =>
    rw [hf] at ok prev
    have hr : r ∈ preservedRegs ∧ r ≠ 10 := by simpa using ok
    have ne : r ≠ Reg4.pc := by
      intro h; subst r
      exact (by decide : Reg4.pc ∉ preservedRegs) hr.1
    have eq := saved r hr.1 hr.2
    simp only [State.reg, ite_eq_right ne] at eq
    exact eq.trans prev

/-- Live inputs at the two prologues and service-table reads, plus the
frame obligations of the platform instructions and the final helper. -/
structure Local (p : PublicData) (m : Mode) (s t : State) : Prop where
  source : Sources p s
  it : need t.pc.toNat ≠ [] → s.itState = 0
  platform : ∀ n, m = .platform n → Preserved s t
  slot : (m = .helper ∨ (∃ n, m = .platform n)) → Fact.slot ∈ need t.pc.toNat →
    read32 t.mem vectorSlot = read32 s.mem vectorSlot

private theorem transfer_sound {elf : Image} {P : Perm32} {p : PublicData}
    {s t : State} {f : Fact} (hf : f ∈ need t.pc.toNat) (loaded : LoadedPool elf s)
    (poolCheck : poolOK elf = true) (inv : Inv p s)
    (run : Segment (linked elf) P s t (mode (linked elf) s.pc))
    (localData : Local p (mode (linked elf) s.pc) s t)
    (check : transfer (linked elf) s.pc f = true) : f.Holds p t := by
  have it := localData.it (List.ne_nil_of_mem hf)
  have src := localData.source
  have slot : f.reg = none → Fact.slot ∈ need t.pc.toNat := by
    cases f <;> simp [Fact.reg] <;> exact hf
  unfold transfer at check
  generalize hm : mode (linked elf) s.pc = m at run localData check
  cases run with
  | single step _ =>
    cases step with
    | @exec i _ hi _ he =>
      simp [hi] at check
      rcases check with set | ⟨prior, keep⟩
      · exact sets_sound loaded poolCheck inv src it set he
      · exact carry (inv f prior) keep it he
  | helper step _ ret =>
    cases step with
    | @exec i _ hi _ he =>
      simp [hi] at check
      obtain ⟨⟨prior, abi⟩,keep⟩ := check
      refine throughCall (carry (inv f prior) keep it he) abi ret.sound.preserved ?_
      intro none
      have ns : noStore i = true := by
        unfold untouched at keep
        rw [none] at keep
        exact keep
      rw [noStore_sound ns it he]
      exact localData.slot (.inl rfl) (slot none)
  | restore => contradiction
  | platform next frame =>
    simp at check
    exact throughCall (inv f check.1) check.2 (fun r hr _ => localData.platform _ rfl r hr)
      (fun hn => localData.slot (.inr ⟨_,rfl⟩) (slot hn))

/-- Prefixes start at reset. Source and ABI obligations attach to the
individual instructions that use them. No final register values are assumed. -/
inductive History (elf : Image) (P : Perm32) (p : PublicData) (start : State) : State → Prop
  | beginBoot (pc : start.pc.toNat = reset) : History elf P p start start
  | next {s t : State} {xs : List Nat} (prev : History elf P p start s)
      (active : flow elf s.pc.toNat = .edges xs)
      (run : Segment (linked elf) P s t (mode (linked elf) s.pc))
      (context : Local p (mode (linked elf) s.pc) s t) : History elf P p start t

theorem History.trace {elf : Image} {P : Perm32} {p : PublicData} {start t : State}
    (run : History elf P p start t) : Trace elf P start t := by
  induction run with
  | beginBoot h => exact .resetPC h
  | next _ active step _ ih => exact .more ih active step

theorem History.invariant {elf : Image} {P : Perm32} {p : PublicData} {start t : State}
    {pcs : List Nat} (ok : checked elf pcs = true) (safe : ProtectsPool P)
    (init : LoadedPool elf start) (run : History elf P p start t) : Inv p t := by
  simp only [checked, Bool.and_eq_true, List.all_eq_true] at ok
  induction run with
  | beginBoot pc =>
    intro f h
    rw [pc, show need reset = [] by decide] at h
    contradiction
  | @next s t xs prev active step context ih =>
    have hs := prev.trace.sound ok.1 safe init
    have linkOK := ok.1
    simp only [certified, Bool.and_eq_true, List.all_eq_true] at linkOK
    have agree := linkOK.2 _ hs.2.1
    simp only [checkPC, active, BitVec.ofNat_toNat, Bool.and_eq_true, beq_iff_eq] at agree
    have data := ok.2 _ hs.2.1
    simp only [dataCheck, active, List.all_eq_true, BitVec.ofNat_toNat] at data
    intro f hf
    exact transfer_sound hf hs.2.2 linkOK.1.2 ih step context
      (data _ (step.sound agree.2) _ hf)

#print axioms History.invariant

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
