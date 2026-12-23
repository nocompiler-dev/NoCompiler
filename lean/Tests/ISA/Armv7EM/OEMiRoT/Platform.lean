import Tests.ISA.Armv7EM.OEMiRoT.IT

/-! Normal privileged execution of the five platform instructions. The base
state has no PRIMASK or MSPLIM. Record the requested special-register write
separately and project onto the core state for the erasure proof. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

inductive ControlWrite where
  | primask (masked : Bool)
  | msplim (operand : Word32)
  | none
  deriving DecidableEq, Repr

def controlWrite (s : State) : ControlWrite :=
  match s.pc.toNat with
  | 0x0c002074 => .primask false
  | 0x0c002086 => .msplim (s.regs 3)
  | 0x0c000670 => .msplim (s.regs 4)
  | _ => .none

/-- STMDB r3, {r0,r1} without writeback. -/
def dbBase (s : State) := s.regs 3 - 8#32
def dbNext (s : State) : State :=
  { s with pc := s.pc + 4, mem := storeRegs s.mem (dbBase s) s [0,1] }

inductive PlatformStep (c : Code) (P : Perm32) (s : State) : State → Nat → Prop
  | system {n} (live : s.halted = false) (fetch : platformOK c s.pc = true)
      (op : (s.pc = 0x0c002074 ∧ n = 2) ∨
        ((s.pc = 0x0c002086 ∨ s.pc = 0x0c000670) ∧ n = 4)) :
      PlatformStep c P s (s.setPc (s.pc + BitVec.ofNat 32 n)) n
  | stmdb (live : s.halted = false) (fetch : platformOK c s.pc = true)
      (pc : s.pc = 0x0c000580 ∨ s.pc = 0x0c0083e6)
      (aligned : aligned32 (dbBase s) 4) (write : P.canWrite (dbBase s) 8) :
      PlatformStep c P s (dbNext s) 4

/-- Successful projected step and the control write issued to the device.
Privilege checks, interrupt delivery and future stack-limit faults are outside this relation. -/
def platformExec (s : State) : Option (State × ControlWrite) :=
  match s.pc.toNat with
  | 0x0c002074 => some (s.setPc (s.pc + 2), .primask false)
  | 0x0c002086 => some (s.setPc (s.pc + 4), .msplim (s.regs 3))
  | 0x0c000670 => some (s.setPc (s.pc + 4), .msplim (s.regs 4))
  | 0x0c000580 | 0x0c0083e6 => some (dbNext s, .none)
  | _ => none

theorem PlatformStep.result {c : Code} {P : Perm32} {s t : State} {n : Nat}
    (h : PlatformStep c P s t n) : platformExec s = some (t,controlWrite s) := by
  cases h with
  | system _ _ op =>
    rcases op with ⟨pc,rfl⟩ | ⟨pc|pc,rfl⟩ <;> simp [platformExec, controlWrite,pc]
  | stmdb _ _ pc =>
    rcases pc with pc|pc <;> simp [platformExec, controlWrite,pc]

theorem db_preserve {s : State} (addr : s.regs 3 = s.regs 13 + 40#32) :
    read32 (dbNext s).mem (s.regs 13 + 60#32) = read32 s.mem (s.regs 13 + 60#32) := by
  let Q : Perm32 := ⟨[],[⟨dbBase s,8⟩]⟩
  have write : Q.canWrite (dbBase s) 8 := by
    intro j hj
    refine ⟨⟨dbBase s,8⟩,by simp [Q],?_⟩
    simp only [Machine.Region.mem,show dbBase s + BitVec.ofNat 32 j - dbBase s =
      BitVec.ofNat 32 j by bv_omega,BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
  have fr := storeRegs_frame [0,1] s.mem (dbBase s) s write
  refine congrArg (BitVec.ofNat 32) (readLE_congr fun j hj => fr _ ?_)
  rintro ⟨r,hr,hm⟩
  simp [Q] at hr
  subst r
  simp only [Machine.Region.mem,dbBase,addr] at hm
  bv_omega

theorem PlatformStep.segment {c : Code} {P : Perm32} {s t : State} {n : Nat}
    (h : PlatformStep c P s t n) : Segment c P s t (.platform n) := by
  cases h with
  | system => exact .platform rfl (fun _ _ => rfl)
  | stmdb _ _ _ _ write =>
    exact .platform rfl (storeRegs_frame [0,1] s.mem (dbBase s) s write)

theorem PlatformStep.boundary {p : PublicData} {c : Code} {P : Perm32} {s t : State} {n : Nat}
    (h : PlatformStep c P s t n) (it : s.itState = expectedIT s.pc.toNat)
    (src : Sources p s) : Boundary p (.platform n) s t := by
  cases h with
  | system live _ op =>
    refine ⟨src,?_,fun _ _ => rfl,?_,fun _ _ => live⟩
    · intro _ _ r hr
      have ne : r ≠ Reg4.pc := fun eq => (by decide : Reg4.pc ∉ preservedRegs) (eq ▸ hr)
      simp [State.reg,State.setPc,ne]
    · intro _ _
      change s.itState = 0
      rcases op with ⟨pc,_⟩ | ⟨pc | pc,_⟩ <;> rw [it,pc] <;> decide
  | stmdb live _ pc =>
    refine ⟨src,?_,?_,?_,fun _ _ => live⟩
    · intro _ _ r hr
      have ne : r ≠ Reg4.pc := fun eq => (by decide : Reg4.pc ∉ preservedRegs) (eq ▸ hr)
      simp [State.reg,dbNext,ne]
    · intro _ slot
      have no : Fact.slot ∉ need (dbNext s).pc.toNat := by
        change Fact.slot ∉ need (s.pc + 4#32).toNat
        rcases pc with pc|pc <;> rw [pc] <;> decide
      exact False.elim (no slot)
    · intro _ _
      change s.itState = 0
      rcases pc with pc|pc <;> rw [it,pc] <;> decide

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
