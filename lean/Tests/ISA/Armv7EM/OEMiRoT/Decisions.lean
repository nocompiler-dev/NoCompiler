import Tests.ISA.Armv7EM.OEMiRoT.Bridge

/-! Public branch observations for the production dispatcher. These are
earlier decisions, not a proof that their producers are secret-independent. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

abbrev Decisions := BitVec 7

def gate : Nat → Option Nat
  | 0x0c000892 => some 0
  | 0x0c005266 => some 1
  | 0x0c0053f8 => some 2
  | 0x0c005400 => some 3
  | 0x0c0053bc => some 4
  | 0x0c00546e => some 5
  | 0x0c005474 => some 6
  | _ => none

def early (z : Decisions) := z.getLsbD 0
def fixedImage (z : Decisions) := z.getLsbD 1 && !z.getLsbD 2 && z.getLsbD 3
def late (z : Decisions) := !fixedImage z && !z.getLsbD 4 && !z.getLsbD 5 && !z.getLsbD 6
def toLoader (z : Decisions) := early z || late z

/-- Untrusted reachability annotations for the seven Z bits. -/
def allowed (z : Decisions) (pc : Nat) : Bool := Id.run do
  let x := pc - 0x0c000000
  if 0x40c ≤ x && x ≤ 0x444 then return toLoader z
  if (0x518 ≤ x && x ≤ 0x686) || x == 0x5406 then return !toLoader z
  if x == 0x894 then return early z
  if (0x89e ≤ x && x ≤ 0x8a2) || (0x51ba ≤ x && x ≤ 0x5266) ||
      (0x53da ≤ x && x ≤ 0x53e0) then return !early z
  let main := !early z && !fixedImage z
  if (0x526a ≤ x && x ≤ 0x53bc) || (0x5410 ≤ x && x ≤ 0x5444) ||
      (0x7a68 ≤ x && x ≤ 0x8410) then return main
  if (0x53be ≤ x && x ≤ 0x53d8) || (0x5480 ≤ x && x ≤ 0x5484) then
    return main && !late z
  if (0x53e2 ≤ x && x ≤ 0x53f8) || (0x540a ≤ x && x ≤ 0x540e) then
    return !early z && z.getLsbD 1
  if 0x53fc ≤ x && x ≤ 0x5400 then return !early z && z.getLsbD 1 && !z.getLsbD 2
  if x == 0x5404 then return !early z && fixedImage z
  if (0x5458 ≤ x && x ≤ 0x546e) || (0x547a ≤ x && x ≤ 0x547e) then
    return main && !z.getLsbD 4
  if x == 0x5470 || x == 0x5472 || x == 0x5474 then return main && !z.getLsbD 4 && !z.getLsbD 5
  if x == 0x5476 then return !early z && late z
  return true

def gateTarget (pc : Addr32) (zero : Bool) : Instr → Option Addr32
  | .bCond cond off width =>
    if cond == 0 || cond == 1 then
      some (if condHolds cond false zero false false then pc + 4 + BitVec.ofInt 32 off
        else pc + BitVec.ofNat 32 width)
    else none
  | _ => none

def feasible (z : Decisions) (pc : Addr32) (i : Option Instr) (dst : Nat) : Bool :=
  match gate pc.toNat with
  | none => true
  | some k => (i.bind (gateTarget pc (z.getLsbD k))).all (fun t => t.toNat == dst)

theorem feasible_step {z : Decisions} {s t : State} {P : Perm32} {c : Code}
    (obs : ∀ k, gate s.pc.toNat = some k → z.getLsbD k = s.flagZ)
    (run : Segment c P s t (mode c s.pc)) (ok : gate s.pc.toNat = none ∨ mode c s.pc = .single) :
    feasible z s.pc (c.instr s.pc) t.pc.toNat = true := by
  unfold feasible
  cases h : gate s.pc.toNat with
  | none => rfl
  | some k =>
    rw [ok.resolve_left (by simp [h])] at run
    cases run with
    | single step _ =>
      cases step with
      | @exec i _ hi _ he =>
        simp only [hi, obs k h]
        change (gateTarget s.pc s.flagZ i).all _ = true
        cases i with
        | bCond cond off width =>
          simp only [gateTarget]
          split
          · rename_i test
            simp at test
            rcases test with rfl | rfl <;>
              simp [exec,Profile.allowsFeature,Instr.feature,itIllegal,spWriteGuard,condHolds] at he ⊢
            all_goals
              cases hz : s.flagZ <;> simp [hz] at he ⊢
              all_goals obtain ⟨hit,he⟩ := he
              all_goals simp [hit] at he
              all_goals first | subst t | obtain ⟨_,rfl⟩ := he
              all_goals simp [State.setPc,Instr.width]
          · rfl
        | _ => rfl

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
