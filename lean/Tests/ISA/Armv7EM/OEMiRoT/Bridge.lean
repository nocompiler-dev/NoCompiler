import NoCompiler.Core.Equiv
import Tests.ISA.Armv7EM.OEMiRoT.Coverage
import NoCompiler.ISA.Armv7EM.Model.Successors
import NoCompiler.ISA.Armv7EM.Model.Adequacy

/-! Correspondence for finite normal prefixes of the H533 boot dispatcher.
Ordinary instructions use Step. A summarized call consumes its actual link
instruction and a returning callee contract. Platform instructions are explicit. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

def flash (elf : Image) (a : Addr32) : Byte :=
  ((elf.byte a.toNat).getD 0).toBitVec

/-- Linked flash, including the bytes between the proof spans. -/
def linked (elf : Image) : Code :=
  ⟨0x0c000000, (Array.range (0x91a6 / 2)).map fun j =>
    readHalf (flash elf) (BitVec.ofNat 32 (0x0c000000 + 2*j))⟩

def pool : List (Addr32 × Word32) :=
  [(0x0c000470,0x0bf97000), (0x0c000474,0x0c0003dd),
   (0x0c0004c8,0x30020000), (0x0c0004cc,0x30034000),
   (0x0c0006ac,0x30020000), (0x0c0006bc,0x0c0003dd), (0x0c0006c0,0x3002021c),
   (0x0c000450,0x3002000c), (0x0c000698,0x3002000c),
   (0x0c005454,0x0c018400), (0x0c008420,0x300234b4),
   (0x0c0008b0,0x30020000), (0x0c0008bc,0x54020c00), (0x0c00034c,0x300258f8)]

def PoolByte (x : Addr32) : Prop :=
  ∃ a v, (a,v) ∈ pool ∧ ∃ j : Nat, j < 4 ∧ x = a + BitVec.ofNat 32 j

def LoadedPool (elf : Image) (s : State) :=
  ∀ a, PoolByte a → s.mem a = flash elf a

def ProtectsPool (P : Perm32) := ∀ a, PoolByte a → ¬ P.writable a

theorem LoadedPool.frame {elf : Image} {s t : State} {P : Perm32}
    (loaded : LoadedPool elf s) (safe : ProtectsPool P) (fr : Frame P s.mem t.mem) :
    LoadedPool elf t := fun a ha => (fr a (safe a ha)).trans (loaded a ha)

def poolOK (elf : Image) : Bool :=
  pool.all fun (a,v) =>
    (List.range 4).all (fun j => (elf.segmentAt (a.toNat+j)).any fun seg =>
      seg.inFile (a.toNat+j) && seg.readable && !seg.writable) &&
    read32 (flash elf) a == v

theorem LoadedPool.word {elf : Image} {s : State} (loaded : LoadedPool elf s)
    (ok : poolOK elf = true) (a : Addr32) (v : Word32) (h : (a,v) ∈ pool) :
    read32 s.mem a = v := by
  have eq : readLE s.mem a 4 = readLE (flash elf) a 4 :=
    readLE_congr fun j hj => loaded _ ⟨a,v,h,j,hj,rfl⟩
  have hv := List.all_eq_true.mp ok (a,v) h
  rw [show read32 s.mem a = read32 (flash elf) a from congrArg (BitVec.ofNat 32) eq]
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.2

private theorem clearIT {s : State} (h : s.itState = 0) : s.inITBlock = false := by
  unfold State.inITBlock; rw [h]; rfl

/-- A real call writes its own return address. Evenness and no wrap are
checked on the ELF side by comparing the masked address with the edge. -/
def link (pc : Addr32) (i : Instr) := (pc + BitVec.ofNat 32 i.width) ||| 1#32

def isCall : Instr → Bool
  | .bl _ | .blx _ => true
  | _ => false

private theorem link_written {s u : State} {i : Instr}
    (hc : isCall i = true) (hit : s.itState = 0)
    (he : exec .base i s = some u) : u.reg Reg4.lr = link s.pc i := by
  cases i <;> simp only [isCall, Bool.false_eq_true] at hc
  all_goals
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, spWriteGuard,
      clearIT hit] at he
    obtain ⟨_, rfl⟩ := he
    simp [hit, link, Instr.width, State.reg, State.setReg, State.setPc,
      State.advanceIT, State.inITBlock, Reg4.lr, Reg4.pc]

/-- The stack value, including the Thumb bit, must be intact. -/
def SavedLink (s : State) (mask : BitVec 16) (lr : Word32) : Prop :=
  (loadRegs s s.mem (s.reg Reg4.sp) (regListIndices mask)).2 = some lr

private theorem pop_pc {s t : State} {mask : BitVec 16} {width : Nat} {lr pc : Word32}
    (hit : s.itState = 0) (saved : SavedLink s mask lr) (valid : bxWritePC lr = some pc)
    (he : exec .base (.pop mask width) s = some t) : t.pc = pc := by
  unfold SavedLink at saved
  simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, spWriteGuard,
    clearIT hit, saved, valid] at he
  obtain ⟨_, _, rfl⟩ := he
  unfold State.advanceIT
  split <;> rfl

/-- Only registers used in the argument slice need to survive the call.
The CRT stack initializer deliberately changes r10. -/
def Stable (u t : State) := ∀ r ∈ preservedRegs, r ≠ 10 → t.reg r = u.reg r

/-- Postcondition for an external helper. The contract is an explicit
assumption until discharged, for example with VerifiedImgF below. -/
structure Returned (P : Perm32) (u t : State) : Prop where
  preserved : Stable u t
  pc : t.pc = returnPc (u.reg Reg4.lr)
  frame : Frame P u.mem t.mem
  clear : t.itState = 0
  live : t.halted = false

theorem Returned.of_verified {c : Code} {u t : State} {D : Dom32} {entry : Addr32}
    {α : Type} {sp : Spec α} {a : α}
    (verified : VerifiedImgF .base c D entry sp)
    (h : NoCompiler.ISA.Armv7EM.Entry D entry u) (pre : sp.pre a u)
    (safe : Protected c (sp.perm a u))
    (ran : Core.Run (Step .base c (sp.perm a u)) (InD D) u t) :
    Returned (sp.perm a u) u t := by
  obtain ⟨done, frame⟩ := Core.Exec.run_all (fun _ _ _ _ h => h)
    (verified a u h pre safe) t ran
  exact ⟨fun r hr _ => done.2.2.2.1 r hr,done.2.1,frame,done.2.2.1,done.1⟩

private theorem bx_return {c : Code} {P : Perm32} {u t : State}
    (hit : u.itState = 0) (hi : c.instr u.pc = some (.bx 14))
    (step : Step .base c P u t) : Returned P u t := by
  have frame := step.frame
  cases step with
  | exec live h _ he =>
    cases Option.some.inj (hi.symm.trans h)
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, clearIT hit,
      spWriteGuard, bxWritePC] at he
    obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := he
    refine ⟨?_, ?_, frame, by simp [State.advanceIT, State.setPc, State.inITBlock, hit],
      by simp [State.advanceIT, State.setPc, State.inITBlock, hit, live]⟩
    · intro r hr _
      have ne : r ≠ Reg4.pc := fun h => (by decide : Reg4.pc ∉ preservedRegs) (h ▸ hr)
      simp [State.advanceIT, State.setPc, State.reg, ne, State.inITBlock, hit]
    · simp [State.advanceIT, State.setPc, returnPc, Reg4.lr, State.inITBlock, hit]

/-- HAL_GPIO_ReadPin, including the conditional MOV after IT NE. -/
def gpioOps : List (Instr × BitVec 8 × BitVec 8) :=
  [(.ldr .w false 0 0 (.off 16) 2,0,0),
   (.logReg .and_ 0 0 1 .lsl 0 true true 2,0,0),
   (.subImm 0 0 0 true true 2,0,0), (.it 1 8,0,0x18),
   (.movImm 0 1 true true none 2,0x18,0)]

def lockOps : List (Instr × BitVec 8 × BitVec 8) :=
  [(.ldrLit .w false 3 16 2,0,0), (.ldr .w false 2 3 (.off 28) 2,0,0),
   (.logImm .orr 2 2 1 false none,0,0), (.str .w 2 3 (.off 28) 2,0,0),
   (.ldr .w false 0 3 (.off 28) 2,0,0), (.mvnReg 0 0 .lsl 0 true true 2,0,0),
   (.logImm .and_ 0 0 1 false none,0,0)]

def deviceOps : List (Instr × BitVec 8 × BitVec 8) :=
  [(.cmpImm 0 100 2,0,0), (.it 0 3,0,3), (.movImm 3 0x08000000 false false (some false) 4,3,6),
   (.movImm 0 0 true true none 2,6,12), (.str .w 3 1 (.off 0) 2,12,24),
   (.movImm 0 0xffffffff false false none 4,24,0)]

def sequenceOK (c : Code) (pc : Addr32) : List (Instr × BitVec 8 × BitVec 8) → Bool
  | [] => c.instr pc == some (.bx 14)
  | (i,_,_) :: ops => c.instr pc == some i && sequenceOK c (pc + BitVec.ofNat 32 i.width) ops

def gpioOK (c : Code) : Bool :=
  sequenceOK c 0x0c003c3c gpioOps

inductive Sequence (c : Code) (P : Perm32) : State → List Instr → State → Prop
  | nil (s) : Sequence c P s [] s
  | cons {s u t i ops} (hi : c.instr s.pc = some i) (step : Step .base c P s u)
      (rest : Sequence c P u ops t) : Sequence c P s (i :: ops) t

set_option maxHeartbeats 4000000 in
private theorem leaf_effect {s t : State} {i : Instr} {before after : BitVec 8}
    (op : (i,before,after) ∈ gpioOps ++ lockOps ++ deviceOps) (it : s.itState = before)
    (he : exec .base i s = some t) :
    t.itState = after ∧ ∀ r : Reg4, r ≠ 0 → r ≠ 2 → r ≠ 3 → r ≠ 15 → t.reg r = s.reg r := by
  simp only [gpioOps, lockOps, deviceOps, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at op
  rcases op with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, State.inITBlock, it,
      spWriteGuard, spWriteOk, Reg4.sp, Reg4.pc, evalAddrMode] at he
    repeat' split at he
    all_goals
      try simp only [Option.some.injEq] at he
      try obtain ⟨_,_,rfl⟩ := he
      try obtain ⟨_,rfl⟩ := he
      try subst t
      all_goals simp [State.advanceIT, State.setPc, State.setNZC, State.setNZCV, State.inITBlock,
        State.setReg, State.setMem, State.reg, Reg4.pc, State.itAdvance, it]
      all_goals intros; simp_all

private def followsIT : BitVec 8 → List (Instr × BitVec 8 × BitVec 8) → Bool
  | it, [] => it == 0
  | it, op :: ops => it == op.2.1 && followsIT op.2.2 ops

private theorem leaf_return {c : Code} {P : Perm32} {s t : State}
    {ops : List (Instr × BitVec 8 × BitVec 8)}
    (valid : ∀ op ∈ ops, op ∈ gpioOps ++ lockOps ++ deviceOps)
    (chain : followsIT s.itState ops = true)
    (run : Sequence c P s (ops.map Prod.fst ++ [.bx 14]) t) : Returned P s t := by
  induction ops generalizing s with
  | nil =>
    cases run with
    | cons hi step rest =>
      cases rest
      exact bx_return (by simpa [followsIT] using chain) hi step
  | cons op ops ih =>
    cases run with
    | @cons _ u _ _ _ hi step rest =>
      simp only [followsIT, Bool.and_eq_true, beq_iff_eq] at chain
      have frame := step.frame
      obtain ⟨after,regs⟩ := show u.itState = op.2.2 ∧ ∀ r : Reg4, r ≠ 0 → r ≠ 2 → r ≠ 3 → r ≠ 15 →
          u.reg r = s.reg r from by
        cases step with
        | exec _ h _ he =>
          cases Option.some.inj (hi.symm.trans h)
          exact leaf_effect (valid op (by simp)) chain.1 he
      have ret := ih (fun o ho => valid o (List.mem_cons_of_mem _ ho))
        (by rw [after]; exact chain.2) rest
      refine ⟨?_,ret.pc.trans (congrArg returnPc (regs 14 (by decide) (by decide) (by decide) (by decide))),
        fun a ha => (ret.frame a ha).trans (frame a ha),ret.clear,ret.live⟩
      intro r hr ne
      exact (ret.preserved r hr ne).trans (regs r
        (fun h => (by decide : 0 ∉ preservedRegs) (h ▸ hr))
        (fun h => (by decide : 2 ∉ preservedRegs) (h ▸ hr))
        (fun h => (by decide : 3 ∉ preservedRegs) (h ▸ hr))
        (fun h => (by decide : 15 ∉ preservedRegs) (h ▸ hr)))

inductive Body (c : Code) (P : Perm32) (u t : State) : Prop where
  | leaf (hit : u.itState = 0) (hi : c.instr u.pc = some (.bx 14))
      (step : Step .base c P u t)
  | stack {v : State} (hit : u.itState = 0)
      (sub : c.instr u.pc = some (.subImm 10 3 65536 false false 4))
      (first : Step .base c P u v) (bx : c.instr v.pc = some (.bx 14))
      (last : Step .base c P v t)
  | gpio (it : u.itState = 0) (run : Sequence c P u (gpioOps.map Prod.fst ++ [.bx 14]) t)
  | lock (it : u.itState = 0) (run : Sequence c P u (lockOps.map Prod.fst ++ [.bx 14]) t)
  | device (it : u.itState = 0) (run : Sequence c P u (deviceOps.map Prod.fst ++ [.bx 14]) t)
  | external (other : u.pc ∉ [0x0c0002e4,0x0c000fa8,0x0c006130,0x0c003c3c,0x0c0035ec,0x0c0061e0])
      (contract : Returned P u t)

theorem Body.sound {c : Code} {P : Perm32} {u t : State}
    (body : Body c P u t) : Returned P u t := by
  cases body with
  | gpio it run =>
    exact leaf_return (ops := gpioOps)
      (fun _ h => by simp [h]) (by rw [it]; decide) run
  | lock it run =>
    exact leaf_return (ops := lockOps)
      (fun _ h => by simp [h]) (by rw [it]; decide) run
  | device it run =>
    exact leaf_return (ops := deviceOps)
      (fun _ h => by simp [h]) (by rw [it]; decide) run
  | external _ h => exact h
  | leaf hit hi step => exact bx_return hit hi step
  | @stack v hit sub first bx last =>
    have frame := first.frame
    cases first with
    | exec _ h _ he =>
      cases Option.some.inj (sub.symm.trans h)
      simp [exec, Profile.allowsFeature, Instr.feature, itIllegal, clearIT hit,
        spWriteGuard, spWriteOk, Reg4.sp, Reg4.pc] at he
      subst v
      have ret := bx_return (by simp [State.advanceIT, State.setPc, State.inITBlock,
        State.setReg, Reg4.pc, hit]) bx last
      refine ⟨?_, ?_, fun a ha => (ret.frame a ha).trans (frame a ha),ret.clear,ret.live⟩
      · intro r hr ne
        rw [ret.preserved r hr ne]
        have npc : r ≠ Reg4.pc := fun h => (by decide : Reg4.pc ∉ preservedRegs) (h ▸ hr)
        simp [State.advanceIT, State.setPc, State.inITBlock, hit, State.reg, State.setReg,
          npc, ne, show (10 : Reg4) ≠ Reg4.pc by decide]
      · rw [ret.pc]
        simp [State.advanceIT, State.setPc, State.inITBlock, hit, State.reg, State.setReg,
          Reg4.lr, Reg4.pc]

inductive Mode where
  | single
  | helper
  | restore (lr : Word32)
  | platform (width : Nat)
  deriving DecidableEq, Repr

def mode (c : Code) (pc : Addr32) : Mode :=
  match pc.toNat with
  | 0x0c0008a2 => .restore 0x0c0051bb
  | 0x0c008408 => .restore 0x0c005349
  | 0x0c008368 => .restore 0x0c0083d1
  | 0x0c002074 => .platform 2
  | 0x0c002086 | 0x0c000670 | 0x0c000580 | 0x0c0083e6 => .platform 4
  | 0x0c0020c8 | 0x0c000336 | 0x0c0051b6 | 0x0c000894 | 0x0c005476 | 0x0c005406
  | 0x0c005344 | 0x0c0083cc => .single
  | _ => if (c.instr pc).any isCall then .helper else .single

/-- Independently compute the successors for comparison with the graph. -/
def predict (c : Code) (pc : Addr32) : Mode → Option (List Nat)
  | .single => do
    let i ← c.instr pc
    let xs ← i.direct pc
    return xs.map BitVec.toNat
  | .helper => do
    let i ← c.instr pc
    if isCall i then return [(returnPc (link pc i)).toNat] else none
  | .restore lr => do
    let some (.pop _ _) := c.instr pc | none
    let dst ← bxWritePC lr
    return [dst.toNat]
  | .platform n => some [(pc + BitVec.ofNat 32 n).toNat]

/-- Platform summaries are tied to the exact unsupported encodings. -/
def platformOK (c : Code) (pc : Addr32) : Bool :=
  match pc.toNat with
  | 0x0c002074 => c.fetchRaw pc == some (.narrow 0xb662)
  | 0x0c002086 => c.fetchRaw pc == some (.wide 0xf383 0x880a)
  | 0x0c000670 => c.fetchRaw pc == some (.wide 0xf384 0x880a)
  | 0x0c000580 | 0x0c0083e6 => c.fetchRaw pc == some (.wide 0xe903 0x0003)
  | _ => true

def checkPC (elf : Image) (c : Code) (addr : Nat) : Bool :=
  let pc := BitVec.ofNat 32 addr
  platformOK c pc && pc.toNat == addr && c.fetchRaw pc == fetch elf addr &&
    match flow elf addr with
    | .edges dst => predict c pc (mode c pc) == some dst
    | .abort | .stop => true

def inlineOK (c : Code) : Bool :=
  sequenceOK c 0x0c0035ec lockOps && sequenceOK c 0x0c0061e0 deviceOps &&
  gpioOK c && c.instr 0x0c0002e4 == some (.subImm 10 3 65536 false false 4) &&
  [0x0c0002e8,0x0c000fa8,0x0c006130].all fun pc => c.instr pc == some (.bx 14)

def certified (elf : Image) (pcs : List Nat) : Bool :=
  let c := linked elf
  inlineOK c && accepts elf pcs && poolOK elf && pcs.all (checkPC elf c)

/-- A dispatcher segment. A POP needs the actual stacked Thumb pointer.
Calls to summarized helpers still execute the BL or BLX instruction. -/
inductive Segment (c : Code) (P : Perm32) (s t : State) : Mode → Prop where
  | single (step : Step .base c P s t)
      (it : ∀ i, c.instr s.pc = some i → i.isBranch = true → s.inITBlock = false) :
      Segment c P s t .single
  | helper {u : State} (step : Step .base c P s u) (it : s.itState = 0)
      (returned : Body c P u t) : Segment c P s t .helper
  | restore {mask : BitVec 16} {width : Nat} {lr : Word32}
      (step : Step .base c P s t) (it : s.itState = 0)
      (pop : c.instr s.pc = some (.pop mask width)) (saved : SavedLink s mask lr) :
      Segment c P s t (.restore lr)
  | platform {n : Nat} (next : t.pc = s.pc + BitVec.ofNat 32 n)
      (frame : Frame P s.mem t.mem) : Segment c P s t (.platform n)

theorem Segment.frame {c : Code} {P : Perm32} {s t : State} {m : Mode}
    (h : Segment c P s t m) : Frame P s.mem t.mem := by
  cases h with
  | single step _ | restore step _ _ _ => exact step.frame
  | helper step _ ret =>
    exact fun a ha => (ret.sound.frame a ha).trans (step.frame a ha)
  | platform _ f => exact f

theorem Segment.sound {c : Code} {P : Perm32} {s t : State} {m : Mode} {xs : List Nat}
    (h : Segment c P s t m) (ok : predict c s.pc m = some xs) : t.pc.toNat ∈ xs := by
  cases h with
  | single step hit =>
    cases hi : c.instr s.pc with
    | none => simp [predict, hi] at ok
    | some i =>
      cases hd : i.direct s.pc with
      | none => simp [predict, hi, hd] at ok
      | some dst =>
        simp [predict, hi, hd] at ok
        subst xs
        exact List.mem_map_of_mem (step.direct hi hd (hit i hi))
  | helper step hit ret =>
    cases step with
    | exec _ hi _ he =>
      simp [predict, hi] at ok
      obtain ⟨hc,rfl⟩ := ok
      rw [ret.sound.pc, link_written hc hit he]
      exact List.mem_cons_self
  | @restore mask width lr step hit pop saved =>
    cases step with
    | exec _ hi _ he =>
      cases Option.some.inj (hi.symm.trans pop)
      cases hv : bxWritePC lr with
      | none => simp [predict, pop, hv] at ok
      | some dst =>
        simp [predict, pop, hv] at ok
        subst xs
        rw [pop_pc hit saved hv he]
        exact List.mem_cons_self
  | platform next _ =>
    simp [predict] at ok
    subst xs
    simp [next, BitVec.toNat_add]

/-- A finite machine prefix ending at an instruction boundary. Intermediate
nodes cannot be terminal or error nodes. No successor membership is assumed. -/
inductive Trace (elf : Image) (P : Perm32) (start : State) : State → Prop where
  | resetPC (pc : start.pc.toNat = reset) : Trace elf P start start
  | more {s t : State} {xs : List Nat} (prev : Trace elf P start s)
      (active : flow elf s.pc.toNat = .edges xs)
      (run : Segment (linked elf) P s t (mode (linked elf) s.pc)) : Trace elf P start t

theorem Trace.sound {elf : Image} {P : Perm32} {start t : State} {pcs : List Nat}
    (ok : certified elf pcs = true) (safe : ProtectsPool P) (init : LoadedPool elf start)
    (run : Trace elf P start t) : Path elf t.pc.toNat ∧ t.pc.toNat ∈ pcs ∧ LoadedPool elf t := by
  simp only [certified, accepts, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ok
  induction run with
  | resetPC pc => rw [pc]; exact ⟨.start, ok.1.1.2.1.2, init⟩
  | @more s t xs _ active step ih =>
    obtain ⟨path, mem, loaded⟩ := ih
    have checked := ok.2 _ mem
    simp only [checkPC, BitVec.ofNat_toNat, active, Bool.and_eq_true, beq_iff_eq] at checked
    have next := step.sound checked.2
    have closed := ok.1.1.2.2 _ mem
    rw [active] at closed
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at closed
    exact ⟨.step path active next, closed.2 _ next, loaded.frame safe step.frame⟩

#print axioms Trace.sound

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
