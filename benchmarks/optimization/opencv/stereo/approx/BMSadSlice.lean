import NoCompiler.ISA.AArch64.Rel.ExactVec
import NoCompiler.Tactic
import Std.Tactic.BVDecide

/-! Conditional machine-code verification for the arithmetic slices of both
StereoBM short-SAD clones. The full suffix code arrays are included for byte
verification; only `arCode` is covered by the machine Run theorem. -/
namespace Stereo.BMSad
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel Arm64
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option nocompiler.native false

def originalArithmetic : Array (BitVec 32) := #[0x2f08a614#32, 0x6e740e52#32, 0x6f08a610#32,
  0x6e700e70#32, 0x0f08a633#32, 0x4f08a631#32, 0x4e732e52#32, 0x4e712e10#32]
def patchedArithmetic : Array (BitVec 32) := #[0x2e312214#32, 0x6e312210#32, 0x4e748652#32, 0x4e708670#32]
def original (second : Bool) : Code :=
  if second then ⟨0x166ffc#64, originalArithmetic ++ #[0xad3fc0b2#32, 0x910041ef#32, 0x910080a5#32,
    0xeb0701ff#32, 0x54fffded#32]⟩
  else ⟨0x165cdc#64, originalArithmetic ++ #[0xad3fc032#32, 0x9100416b#32, 0x91008021#32,
    0xeb06017f#32, 0x54fffded#32]⟩
def patched (second : Bool) : Code :=
  if second then ⟨0x166ffc#64, patchedArithmetic ++ #[0xad3fc0b2#32, 0x910041ef#32, 0x910080a5#32,
    0xeb0701ff#32, 0x54fffe6d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32]⟩
  else ⟨0x165cdc#64, patchedArithmetic ++ #[0xad3fc032#32, 0x9100416b#32, 0x91008021#32,
    0xeb06017f#32, 0x54fffe6d#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32]⟩
def entry (second : Bool) : Word := if second then 0x166ffc else 0x165cdc
def body (second : Bool) : Dom := [((entry second).toNat, 52)]
def exits (second : Bool) : List Word := if second then [0x166fe8,0x167030] else [0x165cc8,0x165d10]

def arithmetic (words : Array (BitVec 32)) : Side := Id.run do
  let mut s := NoCompiler.Rel.entrySide 0
  for w in words do
    match Arm64.decode w with
    | some i =>
      match step1 (fun o m a => .ld o m a) 0 i s with
      | .next t => s := t
      | _ => return s
    | none => return s
  return s

theorem bmsad_unsigned_add (h a : BitVec 64) (hh : h.toNat ≤ 1302) (ha : a.toNat ≤ 62) :
    vlaneU 44 h a = h+a := by
  change BitVec.ofNat 64 ((aslUnsignedSat 16 (simdLaneUInt 16 (h.zeroExtend 128) + simdLaneUInt 16 (a.zeroExtend 128))).toNat % 65536) = h+a
  rw [uint_zext _ (by decide), uint_zext _ (by decide)]
  simp only [show h.toNat % 2^16 = h.toNat by omega, show a.toNat % 2^16 = a.toNat by omega]
  have he : Int.ofNat h.toNat+Int.ofNat a.toNat = Int.ofNat (h.toNat+a.toNat) := rfl
  rw [he, usat_nat]
  have hm : min (h.toNat+a.toNat) (2^16-1) = h.toNat+a.toNat := by omega
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

theorem bmsad_signed_sub (h b : BitVec 64) (hh : h.toNat ≤ 1364) (hb : b.toNat ≤ 62) :
    vlaneU 45 h b = (h-b) &&& 65535#64 := by
  change BitVec.ofNat 64 ((aslSignedSat 16 (simdLaneSInt 16 (h.zeroExtend 128) - simdLaneSInt 16 (b.zeroExtend 128))).toNat % 65536) = _
  rw [sint_zext _ (by decide), sint_zext _ (by decide)]
  simp only [show h.toNat % 2^16 = h.toNat by omega, show b.toNat % 2^16 = b.toNat by omega]
  have hm : ¬2^(16-1) ≤ h.toNat := by omega
  have hn : ¬2^(16-1) ≤ b.toNat := by omega
  rw [ite_eq_right hm, ite_eq_right hn]
  unfold aslSignedSat
  simp only [Nat.one_shiftLeft]
  simp only [Int.ofNat_eq_natCast]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_and, BitVec.toNat_sub]
  rw [intLane_toNat (by decide)]
  change (((((h.toNat : Int) % 65536 - (b.toNat : Int) % 65536) % (2^128 : Int)).toNat % 65536 % 65536) % 2^64) =
    ((2^64 - b.toNat + h.toNat) % 2^64 &&& (65535 % 2^64))
  rw [show (65535 % 2^64 : Nat) = 2^16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega


def inputState : Side := NoCompiler.Rel.entrySide 0

def hTerm (i : Fin 16) : Tm := rdL inputState (if i.val < 8 then 18 else 19) 16 (i.val % 8)
def aTerm (i : Fin 16) : Tm := rdL inputState 16 8 i.val
def bTerm (i : Fin 16) : Tm := rdL inputState 17 8 i.val
def outReg (i : Fin 16) : Nat := if i.val < 8 then 18 else 16

def originalTerm (i : Fin 16) : Tm :=
    vlaneT 13 1 0 (vlaneT 12 1 0 (hTerm i) (aTerm i)) (mskT 16 (sxT 8 (bTerm i)))
def patchedTerm (i : Fin 16) : Tm :=
    mskT 16 (nf (.rop .add (hTerm i) (mskT 16 (nf (.rop .sub (aTerm i) (bTerm i))))))

theorem originalTerms : ∀ i : Fin 16,
    rdL (arithmetic originalArithmetic) (outReg i) 16 (i.val % 8) = originalTerm i := by decide +kernel

theorem patchedTerms : ∀ i : Fin 16,
    rdL (arithmetic patchedArithmetic) (outReg i) 16 (i.val % 8) = patchedTerm i := by decide +kernel

theorem mask16_W (ρ : Env) (t : Tm) : (mskT 16 t).W ρ = (t.W ρ) &&& 65535#64 := by
  rw [mskT_W ρ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_and]
  rw [show (65535#64).toNat = 2^16-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem sx_bounded (b : BitVec 64) (hb : b.toNat ≤ 62) :
    ((b.setWidth 8).signExtend 64) &&& 65535#64 = b := by
  have h : b ≤ 62#64 := by simpa [BitVec.le_def] using hb
  bv_decide

theorem laneValues (ρ : Env) (i : Fin 16) (hu : ρ.u = fpU)
    (hh : ((hTerm i).W ρ).toNat ≤ 1302)
    (ha : ((aTerm i).W ρ).toNat ≤ 62)
    (hb : ((bTerm i).W ρ).toNat ≤ 62) :
    (rdL (arithmetic originalArithmetic) (outReg i) 16 (i.val % 8)).W ρ =
      (rdL (arithmetic patchedArithmetic) (outReg i) 16 (i.val % 8)).W ρ := by
  rw [originalTerms i, patchedTerms i]
  change ρ.u 1449 (ρ.u 1417 ((hTerm i).W ρ) ((aTerm i).W ρ) 0)
    ((mskT 16 (sxT 8 (bTerm i))).W ρ) 0 = _
  rw [hu, mask16_W, sxT_W ρ (by decide), sx_bounded _ hb]
  change vlaneU 45 (vlaneU 44 ((hTerm i).W ρ) ((aTerm i).W ρ)) ((bTerm i).W ρ) = _
  rw [bmsad_unsigned_add _ _ hh ha]
  have hsum : ((hTerm i).W ρ + (aTerm i).W ρ).toNat ≤ 1364 := by
    rw [BitVec.toNat_add]; omega
  rw [bmsad_signed_sub _ _ hsum hb]
  unfold patchedTerm
  rw [mask16_W, nf_W, Tm.W_rop, mask16_W, nf_W, Tm.W_rop]
  change (((hTerm i).W ρ + (aTerm i).W ρ - (bTerm i).W ρ) &&& 65535#64) =
    (((hTerm i).W ρ + (((aTerm i).W ρ - (bTerm i).W ρ) &&& 65535#64)) &&& 65535#64)
  generalize (hTerm i).W ρ = h at *
  generalize (aTerm i).W ρ = a at *
  generalize (bTerm i).W ρ = b at *
  bv_decide


open NoCompiler.Rel.Gen

def arCode (second patch : Bool) : Code :=
  ⟨entry second, if patch then patchedArithmetic else originalArithmetic⟩
def arDom (second patch : Bool) : Dom := [((entry second).toNat, if patch then 16 else 32)]
def arEnd (second patch : Bool) : Word := entry second + (if patch then 16 else 32)
def arCfg (second patch : Bool) : Cfg Code Dom := {
  c := arCode second patch, D := arDom second patch, inDom := isa.inDom,
  cuts := [], dec := Path.lookup, ldf := fun _ op m a => .ld op m a,
  exits := [arEnd second patch] }
def arRun (second patch : Bool) :=
  explore isa (arCfg second patch) 12 [] (entrySide (entry second)) []

def endCheck (second patch : Bool) (o : Side × Path) : Bool :=
  (o.1.pc == some (arEnd second patch)) &&
    (List.finRange 16).all fun i =>
      rdL o.1 (outReg i) 16 (i.val % 8) == (if patch then patchedTerm i else originalTerm i)

theorem arRun_ok (second patch : Bool) :
    (arRun second patch).isSome && ((arRun second patch).getD []).all (endCheck second patch) = true := by
  cases second <;> cases patch <;> decide +kernel

theorem outside_arEnd (second patch : Bool) : ¬ (Machine.Dom.mem (arDom second patch) (arEnd second patch)) := by
  cases second <;> cases patch <;> decide +kernel

theorem arRepresentation (second patch : Bool) (s sf : Arm64.State)
    (hpc : s.pc = entry second) (hlive : s.status = .Running)
    (hra : aligned (NoCompiler.ISA.AArch64.reg s 30) 4)
    (hrun : Run (arCode second patch) (arDom second patch) s sf) :
    ∃ o, Rep (Gen.entryEnv (M:=mach) s) o sf ∧ o.pc = some (arEnd second patch) ∧
       ∀ i : Fin 16, rdL o (outReg i) 16 (i.val % 8) = (if patch then patchedTerm i else originalTerm i) := by
  let ρ := Gen.entryEnv (M:=mach) s
  have hentry : Rep ρ (entrySide (entry second)) s :=
    Gen.entrySide_rep (M:=mach) 30 s (entry second) hpc hlive trivial
  obtain ⟨n, hn⟩ := Core.Run.toN hrun
  obtain ⟨outs, houts⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.mp (arRun_ok second patch)).1
  have hchk : outs.all (endCheck second patch) = true := by
    have h := (Bool.and_eq_true_iff.mp (arRun_ok second patch)).2
    rw [houts] at h; exact h
  have hx : explore isa (arCfg second patch) 12 [] (entrySide (entry second)) [] = some outs := houts
  have hret : mach.retOk (ρ.w isa.ra) := by
    change aligned (Gen.regN (M:=mach) s 30) 4
    change aligned (if 30 < 32 then mach.reg s 30 else _) 4
    simp only [of_decide_eq_true (by decide : decide (30 < 32) = true), ite_true]
    exact hra
  obtain ⟨o, ho, _, u, m, hrep, hrun', _, _⟩ :=
    explore_sound sym_sound (arCfg second patch) rfl lookup_sound (by unfold LdSound; intros; rfl)
      (callsOk_nil rfl) hret rfl _ _ _ _ _ hx s n hentry (by intro _ h; cases h)
      (by rfl) hn
  have hco := List.all_eq_true.mp hchk o ho
  have hp : o.1.pc = some (arEnd second patch) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hco).1
  have hpu : u.pc = arEnd second patch := by
    have h := hrep.1
    rw [hp] at h; exact h
  have houtside : ¬ mach.inD (arDom second patch) u := by
    intro hu
    have := hu.1
    change Machine.Dom.mem (arDom second patch) u.pc at this
    rw [hpu] at this
    exact outside_arEnd second patch this
  have hf : sf = u := Core.Run.N.final hrun' houtside
  subst sf
  refine ⟨o.1,hrep,hp,?_⟩
  intro i
  exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hco).2 i (List.mem_finRange i))

/-- Arithmetic output lane equality for actual bounded machine runs at either clone. -/
theorem machineArithmetic (second : Bool) (s l r : Arm64.State)
    (hpc : s.pc = entry second) (hlive : s.status = .Running)
    (hra : aligned (NoCompiler.ISA.AArch64.reg s 30) 4)
    (bounds : ∀ i : Fin 16,
      (laneN (vreg s (if i.val < 8 then 18 else 19)) 16 (i.val % 8)).toNat ≤ 1302 ∧
      (laneN (vreg s 16) 8 i.val).toNat ≤ 62 ∧
      (laneN (vreg s 17) 8 i.val).toNat ≤ 62)
    (hl : Run (arCode second false) (arDom second false) s l)
    (hr : Run (arCode second true) (arDom second true) s r) :
    ∀ i : Fin 16, laneN (vreg l (outReg i)) 16 (i.val % 8) =
      laneN (vreg r (outReg i)) 16 (i.val % 8) := by
  obtain ⟨ol, rl, _, tl⟩ := arRepresentation second false s l hpc hlive hra hl
  obtain ⟨orr, rr, _, tr⟩ := arRepresentation second true s r hpc hlive hra hr
  intro i
  have hi : i.val % 8 < 128 / 16 := by omega
  have hj : outReg i < 32 := by unfold outReg; split <;> decide
  rw [← rdL_W rl.vrep hj (by decide : okE 16 = true) hi,
      ← rdL_W rr.vrep hj (by decide : okE 16 = true) hi, tl i, tr i]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have re : Rep (Gen.entryEnv (M:=mach) s) (entrySide (entry second)) s :=
    Gen.entrySide_rep (M:=mach) 30 s (entry second) hpc hlive trivial
  have vrep : VRep (Gen.entryEnv (M:=mach) s) inputState.regs s := re.vrep
  have hh := rdL_W vrep (show (if i.val < 8 then 18 else 19) < 32 by split <;> decide) (by decide : okE 16 = true) hi
  have ha := rdL_W vrep (show 16 < 32 by decide) (by decide : okE 8 = true) (show i.val < 128 / 8 by exact i.isLt)
  have hb := rdL_W vrep (show 17 < 32 by decide) (by decide : okE 8 = true) (show i.val < 128 / 8 by exact i.isLt)
  rw [← originalTerms i, ← patchedTerms i]
  apply laneValues _ i rfl
  · unfold hTerm; rw [hh]; exact (bounds i).1
  · unfold aTerm; rw [ha]; exact (bounds i).2.1
  · unfold bTerm; rw [hb]; exact (bounds i).2.2

/-- A short horizontal SAD is bounded by 62 times its support size. -/
theorem sadSumBound (xs : List Nat) (bounded : ∀ x ∈ xs, x ≤ 62) :
    xs.sum ≤ 62*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have hs := ih (by intro y hy; exact bounded y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

/-- Replacing one outgoing byte with one incoming byte maintains the bound
for window size <=21. The arithmetic update equals the new rolling sum.
Connecting the concrete loads and stores to this window invariant remains a
whole-loop obligation. -/
theorem sadWindowUpdate (outgoing incoming : Nat) (rest : List Nat)
    (hlen : rest.length < 21) (ho : outgoing ≤ 62) (hi : incoming ≤ 62)
    (hr : ∀ x ∈ rest, x ≤ 62) :
    outgoing + rest.sum ≤ 1302 ∧
    incoming + rest.sum ≤ 1302 ∧
    outgoing + rest.sum + incoming - outgoing = incoming + rest.sum := by
  have hb := sadSumBound rest hr
  omega

/-- Diagnostic attempt to prove the entire common-entry suffix including STP,
pointer updates, CMP and both branch exits. It supplies all computed SAD
lane equalities and excludes only scratch vectors from observation. The
checker currently returns false even under these facts. This is an optional
attempt, not a theorem or a counterexample. -/
def sadFacts : List Tm :=
  ([(18,0),(18,1),(16,0),(16,1)].map fun (r,lane) =>
    .br .beq (rdL (arithmetic originalArithmetic) r 64 lane)
       (rdL (arithmetic patchedArithmetic) r 64 lane)) ++
  ([18,16].flatMap fun r => (List.range 8).map fun lane =>
    .br .beq (rdL (arithmetic originalArithmetic) r 16 lane)
       (rdL (arithmetic patchedArithmetic) r 16 lane))

def observed : List (Nat × Nat) :=
  ExactVec.allHalves.filter (fun p => !(p.1 == 17 || p.1 == 19 || p.1 == 20))

def certificate (second : Bool) : Cert := {
  outs := List.finRange 32, zone := 0, pre := sadFacts, exits := exits second,
  search := false }

def suffixAttempt (second : Bool) : Bool :=
  ExactVec.check (original second) (body second) (entry second)
    (patched second) (body second) (entry second) (certificate second) observed


end Stereo.BMSad
#print axioms Stereo.BMSad.machineArithmetic
#print axioms Stereo.BMSad.sadWindowUpdate
