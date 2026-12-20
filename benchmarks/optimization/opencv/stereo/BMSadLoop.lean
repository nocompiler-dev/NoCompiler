import BMSadIteration
namespace StereoApprox
open Arm64
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
def originalHeadA (s : Arm64.State) : Arm64.State := originalIteration tailA (executeWords prefixA s)
def optimizedHeadA (s : Arm64.State) : Arm64.State := finishBranch 0x165cc8
    (executeWords tailA (executeWords [0x6e312210, 0x4e748652, 0x4e708670] (executeWords [0x2e312214] (executeWords prefixA s))))

/-- The original starting state's scratch values cannot influence the replacement iteration. -/
theorem optimizedHeadA_norm (s : Arm64.State) (hperm : PrefixPermissions s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64))) :
    optimizedHeadA s = optimizedHeadA (headNorm s) := by
  have hn : PrefixPermissions (headNorm s) (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)) :=
    (prefixPermissions_norm s _ _ _ _).2 hperm
  have hs := prefixA_actual s hperm
  have ht := prefixA_actual (headNorm s) hn
  have hfirst := prefix_first_opt s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64))
  have hx := (congrArg (executeWords [0x2e312214]) hs).trans
    (hfirst.trans (congrArg (executeWords [0x2e312214]) ht).symm)
  exact congrArg (fun t => finishBranch 0x165cc8
    (executeWords tailA (executeWords [0x6e312210, 0x4e748652, 0x4e708670] t))) hx

theorem optimizedHeadA_iteration (s : Arm64.State) :
    optimizedHeadA s = optimizedIteration 0x165cc8 tailA (executeWords prefixA s) := by
  simp only [optimizedHeadA, optimizedIteration, optimizedArithmetic, execute_cons]

/-- Conditional simulation from related loop-head states, including differing
scratch values from a preceding iteration. -/
theorem head_stepA (s t : Arm64.State) (hrel : norm s = norm t) (hpc' : s.pc = t.pc)
    (hperm : PrefixPermissions s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)))
    (hdata : ArithmeticRanges (executeWords prefixA s))
    (hpc : (executeWords prefixA s).pc = 0x165cdc#64)
    (hstore : TailPermission (executeWords prefixA s) 1) :
    norm (originalHeadA s) = norm (optimizedHeadA t) ∧
    (originalHeadA s).pc = (optimizedHeadA t).pc := by
  have hnorm := headNorm_eq s t hrel hpc'
  have hpermT : PrefixPermissions t (t.regs.read 0 + t.regs.read 11) (t.regs.read 10 + t.regs.read 11) (t.regs.read 12 + t.regs.read 11) (t.regs.read 1 + (-16#64)) := by
    have h1 : PrefixPermissions (headNorm s) (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)) := (prefixPermissions_norm _ _ _ _ _).2 hperm
    rw [hnorm] at h1
    have hg := congrArg Arm64.State.regs hrel
    change s.regs = t.regs at hg
    rw [hg] at h1
    exact (prefixPermissions_norm _ _ _ _ _).1 h1
  have hs := optimizedHeadA_norm s hperm
  have ht := optimizedHeadA_norm t hpermT
  have horig := iterationA (executeWords prefixA s) hdata hpc hstore
  have hopt : optimizedHeadA s = optimizedHeadA t := hs.trans ((congrArg optimizedHeadA hnorm).trans ht.symm)
  have hm := optimizedHeadA_iteration s
  exact ⟨horig.1.trans ((congrArg norm hm.symm).trans (congrArg norm hopt)),
    horig.2.trans ((congrArg Arm64.State.pc hm.symm).trans (congrArg Arm64.State.pc hopt))⟩

def originalHeadB (s : Arm64.State) : Arm64.State := originalIteration tailB (executeWords prefixB s)
def optimizedHeadB (s : Arm64.State) : Arm64.State := finishBranch 0x166fe8
    (executeWords tailB (executeWords [0x6e312210, 0x4e748652, 0x4e708670] (executeWords [0x2e312214] (executeWords prefixB s))))

/-- The original starting state's scratch values cannot influence the replacement iteration. -/
theorem optimizedHeadB_norm (s : Arm64.State) (hperm : PrefixPermissions s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64))) :
    optimizedHeadB s = optimizedHeadB (headNorm s) := by
  have hn : PrefixPermissions (headNorm s) (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)) :=
    (prefixPermissions_norm s _ _ _ _).2 hperm
  have hs := prefixB_actual s hperm
  have ht := prefixB_actual (headNorm s) hn
  have hfirst := prefix_first_opt s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64))
  have hx := (congrArg (executeWords [0x2e312214]) hs).trans
    (hfirst.trans (congrArg (executeWords [0x2e312214]) ht).symm)
  exact congrArg (fun t => finishBranch 0x166fe8
    (executeWords tailB (executeWords [0x6e312210, 0x4e748652, 0x4e708670] t))) hx

theorem optimizedHeadB_iteration (s : Arm64.State) :
    optimizedHeadB s = optimizedIteration 0x166fe8 tailB (executeWords prefixB s) := by
  simp only [optimizedHeadB, optimizedIteration, optimizedArithmetic, execute_cons]

/-- Conditional simulation from related loop-head states, including differing
scratch values from a preceding iteration. -/
theorem head_stepB (s t : Arm64.State) (hrel : norm s = norm t) (hpc' : s.pc = t.pc)
    (hperm : PrefixPermissions s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)))
    (hdata : ArithmeticRanges (executeWords prefixB s))
    (hpc : (executeWords prefixB s).pc = 0x166ffc#64)
    (hstore : TailPermission (executeWords prefixB s) 5) :
    norm (originalHeadB s) = norm (optimizedHeadB t) ∧
    (originalHeadB s).pc = (optimizedHeadB t).pc := by
  have hnorm := headNorm_eq s t hrel hpc'
  have hpermT : PrefixPermissions t (t.regs.read 28 + t.regs.read 15) (t.regs.read 8 + t.regs.read 15) (t.regs.read 3 + t.regs.read 15) (t.regs.read 5 + (-16#64)) := by
    have h1 : PrefixPermissions (headNorm s) (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)) := (prefixPermissions_norm _ _ _ _ _).2 hperm
    rw [hnorm] at h1
    have hg := congrArg Arm64.State.regs hrel
    change s.regs = t.regs at hg
    rw [hg] at h1
    exact (prefixPermissions_norm _ _ _ _ _).1 h1
  have hs := optimizedHeadB_norm s hperm
  have ht := optimizedHeadB_norm t hpermT
  have horig := iterationB (executeWords prefixB s) hdata hpc hstore
  have hopt : optimizedHeadB s = optimizedHeadB t := hs.trans ((congrArg optimizedHeadB hnorm).trans ht.symm)
  have hm := optimizedHeadB_iteration s
  exact ⟨horig.1.trans ((congrArg norm hm.symm).trans (congrArg norm hopt)),
    horig.2.trans ((congrArg Arm64.State.pc hm.symm).trans (congrArg Arm64.State.pc hopt))⟩

theorem ranges_setPC (s : Arm64.State) (pc : BitVec 64) (h : ArithmeticRanges s) : ArithmeticRanges (s.setPC pc) := h

theorem permission_setPC (s : Arm64.State) (pc : BitVec 64) (r : BitVec 5) (h : TailPermission s r) : TailPermission (s.setPC pc) r := h

/-- The actual prefix discharges the arithmetic-entry range and PC assumptions. -/
theorem head_contractA (s : Arm64.State) (hpc : s.pc = 0x165cc8#64)
    (hperm : PrefixPermissions s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)))
    (hdata : PrefixBounds s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)))
    (hstore : TailPermission (prefixResult s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64))) 1) :
    ArithmeticRanges (executeWords prefixA s) ∧ (executeWords prefixA s).pc = 0x165cdc#64 ∧
    TailPermission (executeWords prefixA s) 1 := by
  have hactual := prefixA_actual s hperm
  have hr := ranges_setPC _ (s.pc + 20#64) (prefix_ranges s _ _ _ _ hdata)
  have hsp := permission_setPC _ (s.pc + 20#64) 1 hstore
  have hp := congrArg Arm64.State.pc hactual
  change (executeWords prefixA s).pc = s.pc + 20#64 at hp
  have haddr : s.pc + 20#64 = 0x165cdc#64 := by rw [hpc]; decide
  exact ⟨Eq.mpr (congrArg ArithmeticRanges hactual) hr, hp.trans haddr,
    Eq.mpr (congrArg (fun x => TailPermission x 1) hactual) hsp⟩

/-- The actual prefix discharges the arithmetic-entry range and PC assumptions. -/
theorem head_contractB (s : Arm64.State) (hpc : s.pc = 0x166fe8#64)
    (hperm : PrefixPermissions s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)))
    (hdata : PrefixBounds s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)))
    (hstore : TailPermission (prefixResult s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64))) 5) :
    ArithmeticRanges (executeWords prefixB s) ∧ (executeWords prefixB s).pc = 0x166ffc#64 ∧
    TailPermission (executeWords prefixB s) 5 := by
  have hactual := prefixB_actual s hperm
  have hr := ranges_setPC _ (s.pc + 20#64) (prefix_ranges s _ _ _ _ hdata)
  have hsp := permission_setPC _ (s.pc + 20#64) 5 hstore
  have hp := congrArg Arm64.State.pc hactual
  change (executeWords prefixB s).pc = s.pc + 20#64 at hp
  have haddr : s.pc + 20#64 = 0x166ffc#64 := by rw [hpc]; decide
  exact ⟨Eq.mpr (congrArg ArithmeticRanges hactual) hr, hp.trans haddr,
    Eq.mpr (congrArg (fun x => TailPermission x 5) hactual) hsp⟩

/-- Required data and permission invariant at each reached original loop head. -/
def HeadValidA (s : Arm64.State) : Prop :=
  PrefixPermissions s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)) ∧
  PrefixBounds s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64)) ∧
  TailPermission (prefixResult s (s.regs.read 0 + s.regs.read 11) (s.regs.read 10 + s.regs.read 11) (s.regs.read 12 + s.regs.read 11) (s.regs.read 1 + (-16#64))) 1

theorem related_stepA (s t : Arm64.State) (hpc : s.pc = 0x165cc8#64)
    (hrel : norm s = norm t) (hsame : s.pc = t.pc) (h : HeadValidA s) :
    norm (originalHeadA s) = norm (optimizedHeadA t) ∧
    (originalHeadA s).pc = (optimizedHeadA t).pc := by
  obtain ⟨hperm, hdata, hstore⟩ := h
  obtain ⟨hr, hp, hs⟩ := head_contractA s hpc hperm hdata hstore
  exact head_stepA s t hrel hsame hperm hr hp hs

/-- Required data and permission invariant at each reached original loop head. -/
def HeadValidB (s : Arm64.State) : Prop :=
  PrefixPermissions s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)) ∧
  PrefixBounds s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64)) ∧
  TailPermission (prefixResult s (s.regs.read 28 + s.regs.read 15) (s.regs.read 8 + s.regs.read 15) (s.regs.read 3 + s.regs.read 15) (s.regs.read 5 + (-16#64))) 5

theorem related_stepB (s t : Arm64.State) (hpc : s.pc = 0x166fe8#64)
    (hrel : norm s = norm t) (hsame : s.pc = t.pc) (h : HeadValidB s) :
    norm (originalHeadB s) = norm (optimizedHeadB t) ∧
    (originalHeadB s).pc = (optimizedHeadB t).pc := by
  obtain ⟨hperm, hdata, hstore⟩ := h
  obtain ⟨hr, hp, hs⟩ := head_contractB s hpc hperm hdata hstore
  exact head_stepB s t hrel hsame hperm hr hp hs

/-- Execute at most `fuel` decoded iterations, stopping at the first
successor outside the loop head. The actual replacement padding is inside
`optimizedHeadA`/`optimizedHeadB` and runs only on fallthrough. -/
def runLoop (iteration : Arm64.State → Arm64.State) (head : BitVec 64) : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n+1, s => if s.pc = head then runLoop iteration head n (iteration s) else s

/-- The input content/permission invariant must hold at each reached head.
This records the precise obligation left to caller initialization and the
sliding window's data-structure invariant. -/
def LoopValid (iteration : Arm64.State → Arm64.State) (head : BitVec 64)
    (valid : Arm64.State → Prop) : Nat → Arm64.State → Prop
  | 0, _ => True
  | n+1, s => if s.pc = head then valid s ∧ LoopValid iteration head valid n (iteration s) else True

/-- The related-step proof composes by induction and the equal-PC invariant
ensures both sides stop at the same iteration or return to the same head. -/
theorem runLoop_equiv (f g : Arm64.State → Arm64.State) (head : BitVec 64) (valid : Arm64.State → Prop)
    (step : ∀ s t : Arm64.State, s.pc = head → norm s = norm t → s.pc = t.pc → valid s →
      norm (f s) = norm (g t) ∧ (f s).pc = (g t).pc)
    (n : Nat) (s t : Arm64.State) (hr : norm s = norm t) (hp : s.pc = t.pc)
    (hv : LoopValid f head valid n s) :
    norm (runLoop f head n s) = norm (runLoop g head n t) ∧
    (runLoop f head n s).pc = (runLoop g head n t).pc := by
  induction n generalizing s t with
  | zero => exact ⟨hr,hp⟩
  | succ n ih =>
    by_cases hs : s.pc = head
    · have ht : t.pc = head := hp.symm.trans hs
      simp only [LoopValid, hs, ite_true] at hv
      simp only [runLoop, hs, ht, ite_true]
      have H := step s t hs hr hp hv.1
      exact ih _ _ H.1 H.2 hv.2
    · have ht : t.pc ≠ head := fun h => hs (hp.trans h)
      simp only [runLoop, hs, ht, ite_false]
      exact ⟨hr,hp⟩

/-- Both actual ELF clone loops agree for every finite run under the
explicit per-head contract. Only v17/v19/v20 are excluded from the state
observation; the PC is compared exactly. -/
theorem loopA_equiv (n : Nat) (s t : Arm64.State) (hr : norm s = norm t) (hp : s.pc = t.pc)
    (hv : LoopValid originalHeadA 0x165cc8 HeadValidA n s) :
    norm (runLoop originalHeadA 0x165cc8 n s) = norm (runLoop optimizedHeadA 0x165cc8 n t) ∧
    (runLoop originalHeadA 0x165cc8 n s).pc = (runLoop optimizedHeadA 0x165cc8 n t).pc :=
  runLoop_equiv _ _ _ _ related_stepA n s t hr hp hv

theorem loopB_equiv (n : Nat) (s t : Arm64.State) (hr : norm s = norm t) (hp : s.pc = t.pc)
    (hv : LoopValid originalHeadB 0x166fe8 HeadValidB n s) :
    norm (runLoop originalHeadB 0x166fe8 n s) = norm (runLoop optimizedHeadB 0x166fe8 n t) ∧
    (runLoop originalHeadB 0x166fe8 n s).pc = (runLoop optimizedHeadB 0x166fe8 n t).pc :=
  runLoop_equiv _ _ _ _ related_stepB n s t hr hp hv

theorem originalBranch_pc (s : Arm64.State) :
    (executeWords [0x54fffded] s).pc = if ConditionHolds .LE s.pstate then s.pc + (-68#64) else s.pc + 4#64 := by
  change (if ConditionHolds .LE s.pstate then s.setPC (s.pc + (-68#64)) else s.advancePC).pc = _
  cases h : ConditionHolds .LE s.pstate <;> simp only [Bool.false_eq_true, ite_false, ite_true, State.setPC, State.advancePC]

/-- Every valid original iteration either returns to the loop entry or reaches
its common fallthrough exit. The related-step theorem gives the same PC on the replacement. -/
theorem head_pcA (s : Arm64.State) (hpc : s.pc = 0x165cc8#64) (h : HeadValidA s) :
    (originalHeadA s).pc = 0x165cc8#64 ∨ (originalHeadA s).pc = 0x165d10#64 := by
  obtain ⟨hperm, hdata, hstore⟩ := h
  obtain ⟨hr, hp, hs⟩ := head_contractA s hpc hperm hdata hstore
  have hpcL : (executeWords originalArithmetic (executeWords prefixA s)).pc = 0x165cfc#64 := by
    change (executeWords prefixA s).pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    rw [hp]; decide
  have htail := tailA_pc _ (origTailPermission _ _ hs)
  have hbranch : (executeWords tailA (executeWords originalArithmetic (executeWords prefixA s))).pc = 0x165d0c#64 := by
    rw [htail, hpcL]; decide
  unfold originalHeadA originalIteration
  rw [originalBranch_pc, hbranch]
  split <;> decide

/-- Every valid original iteration either returns to the loop entry or reaches
its common fallthrough exit. The related-step theorem gives the same PC on the replacement. -/
theorem head_pcB (s : Arm64.State) (hpc : s.pc = 0x166fe8#64) (h : HeadValidB s) :
    (originalHeadB s).pc = 0x166fe8#64 ∨ (originalHeadB s).pc = 0x167030#64 := by
  obtain ⟨hperm, hdata, hstore⟩ := h
  obtain ⟨hr, hp, hs⟩ := head_contractB s hpc hperm hdata hstore
  have hpcL : (executeWords originalArithmetic (executeWords prefixB s)).pc = 0x16701c#64 := by
    change (executeWords prefixB s).pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    rw [hp]; decide
  have htail := tailB_pc _ (origTailPermission _ _ hs)
  have hbranch : (executeWords tailB (executeWords originalArithmetic (executeWords prefixB s))).pc = 0x16702c#64 := by
    rw [htail, hpcL]; decide
  unfold originalHeadB originalIteration
  rw [originalBranch_pc, hbranch]
  split <;> decide

/-- A run either exhausts its iteration fuel at the head or reaches the
common fallthrough exit. -/
theorem runLoop_pc (f : Arm64.State → Arm64.State) (head exit : BitVec 64)
    (valid : Arm64.State → Prop) (step : ∀ s, s.pc = head → valid s → (f s).pc = head ∨ (f s).pc = exit)
    (n : Nat) (s : Arm64.State) (hp : s.pc = head ∨ s.pc = exit)
    (hv : LoopValid f head valid n s) :
    (runLoop f head n s).pc = head ∨ (runLoop f head n s).pc = exit := by
  induction n generalizing s with
  | zero => exact hp
  | succ n ih =>
    by_cases hs : s.pc = head
    · simp only [LoopValid, hs, ite_true] at hv
      simp only [runLoop, hs, ite_true]
      exact ih _ (step s hs hv.1) hv.2
    · simpa only [runLoop, hs, ite_false] using hp

theorem loopA_pc (n : Nat) (s : Arm64.State) (hp : s.pc = 0x165cc8#64)
    (hv : LoopValid originalHeadA 0x165cc8 HeadValidA n s) :
    (runLoop originalHeadA 0x165cc8 n s).pc = 0x165cc8#64 ∨
    (runLoop originalHeadA 0x165cc8 n s).pc = 0x165d10#64 :=
  runLoop_pc _ _ _ _ head_pcA n s (.inl hp) hv

theorem loopB_pc (n : Nat) (s : Arm64.State) (hp : s.pc = 0x166fe8#64)
    (hv : LoopValid originalHeadB 0x166fe8 HeadValidB n s) :
    (runLoop originalHeadB 0x166fe8 n s).pc = 0x166fe8#64 ∨
    (runLoop originalHeadB 0x166fe8 n s).pc = 0x167030#64 :=
  runLoop_pc _ _ _ _ head_pcB n s (.inl hp) hv

end StereoApprox

#print axioms StereoApprox.loopA_equiv
#print axioms StereoApprox.loopB_equiv
#print axioms StereoApprox.head_pcA
#print axioms StereoApprox.head_pcB
