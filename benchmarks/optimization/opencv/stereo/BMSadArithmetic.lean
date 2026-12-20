import NoCompiler.ISA.AArch64.Rel.SoundVecSat

namespace StereoApprox
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
open Arm64 NoCompiler.ISA.AArch64.Rel

/-- Range of UABD when the prefilter emits bytes in [0,2*cap]. -/
theorem incoming_range (cap a b : Int) (hc : 0 ≤ cap ∧ cap ≤ 31)
    (ha : 0 ≤ a ∧ a ≤ 2*cap) (hb : 0 ≤ b ∧ b ≤ 2*cap) :
    (0 : Int) ≤ ((a-b).natAbs : Int) ∧ ((a-b).natAbs : Int) ≤ 62 := by omega

/-- `rest` is the sum of the other window elements, after removing the
outgoing term. This content invariant implies the range for the next update. -/
theorem sad_range (window cap rest incoming outgoing : Int)
    (hw : 1 ≤ window ∧ window ≤ 21) (hc : 0 ≤ cap ∧ cap ≤ 31)
    (hr : 0 ≤ rest ∧ rest ≤ (window-1)*62)
    (hi : 0 ≤ incoming ∧ incoming ≤ 2*cap)
    (ho : 0 ≤ outgoing ∧ outgoing ≤ 2*cap) :
    0 ≤ rest + outgoing ∧ rest + outgoing ≤ 1302 ∧
    0 ≤ rest + outgoing + incoming ∧ rest + outgoing + incoming ≤ 1364 ∧
    0 ≤ rest + incoming ∧ rest + incoming ≤ 1302 := by omega

/-- Trusted saturation predicates on the two baseline arithmetic operations
are false, including when QC is already set at entry. -/
theorem sad_no_saturation (h incoming outgoing : Int)
    (hh : 0 ≤ h ∧ h ≤ 1302) (hi : 0 ≤ incoming ∧ incoming ≤ 62)
    (ho : 0 ≤ outgoing ∧ outgoing ≤ 62) :
    aslSatFlag 16 (h + incoming) true = false ∧
    aslSatFlag 16 (h + incoming - outgoing) false = false := by
  simp [aslSatFlag, aslUnsignedSatFlag, aslSignedSatFlag]; omega

/-- The actual signed-saturating value helper produces the same low bits as
USUBL followed by modular ADD, whenever the input ranges hold. -/
theorem sad_model_delta (h incoming outgoing : Int)
    (hh : 0 ≤ h ∧ h ≤ 1302) (hi : 0 ≤ incoming ∧ incoming ≤ 62)
    (ho : 0 ≤ outgoing ∧ outgoing ≤ 62) :
    aslSat 16 (h + incoming - outgoing) false =
      intToSimdLane 16 (h + (incoming - outgoing)) := by
  unfold aslSat aslSignedSat
  simp only [Bool.false_eq_true, ite_false, show (Int.ofNat (1 <<< (16 - 1))) = 32768 by decide]
  split <;> try omega
  split <;> try omega
  congr 1
  omega

/-- The unsigned saturation helper agrees with the exact positive sum. -/
theorem sad_model_add (h incoming : Int)
    (hh : 0 ≤ h ∧ h ≤ 1302) (hi : 0 ≤ incoming ∧ incoming ≤ 62) :
    aslSat 16 (h + incoming) true = BitVec.ofNat 128 (h + incoming).toNat := by
  unfold aslSat aslUnsignedSat
  simp only [ite_true, show (Int.ofNat (1 <<< 16)) = 65536 by decide]
  split <;> try omega
  split <;> try omega
  rfl

/-- Every byte of the actual UABD evaluator is within the cap-derived bound. -/
theorem uabd_lanes (a b : BitVec 128) (ha : ∀ i, i < 16 → (laneN a 8 i).toNat ≤ 62)
    (hb : ∀ i, i < 16 → (laneN b 8 i).toNat ≤ 62) (i : Nat) (hi : i < 16) :
    (laneN ((evalSimdThreeSameExt true true 0#2 0b01110#5 0 a b).toOption.getD 0) 8 i).toNat ≤ 62 := by
  change (laneN (zipSimdLanes true 8 a b (fun x y => BitVec.ofNat 128
    (simdLaneUInt 8 x - simdLaneUInt 8 y).natAbs)) 8 i).toNat ≤ 62
  rw [laneN_zip (by decide), ite_eq_left (show i < (if true then 128 else 64)/8 from hi)]
  rw [simdLaneUInt_lane (by decide), simdLaneUInt_lane (by decide)]
  simp only [BitVec.toNat_ofNat]
  have h := incoming_range 31 (laneN a 8 i).toNat (laneN b 8 i).toNat
    (by omega) (by have := ha i hi; omega) (by have := hb i hi; omega)
  omega

/-- Both USUBL and USUBL2 compute the modular difference of the selected
actual unsigned byte lanes. -/
theorem usubl_lane (q : Bool) (a b : BitVec 128) (i : Nat) (hi : i < 8) :
    laneN (evalSimdThreeDiff q true 0#2 2#4 0 a b) 16 i =
      BitVec.ofNat 64 (BitVec.ofInt 16 ((laneN a 8 (i + if q then 8 else 0)).toNat -
        ((laneN b 8 (i + if q then 8 else 0)).toNat : Int))).toNat := by
  rw [evalSimdThreeDiff_fold (opc := 2#4) q true 0#2 0 a b (by decide), fold_pack]
  change laneN (pack 16 (fun j => intToSimdLane 16 (diffV 2 true 8 q 0 a b j)) 8) 16 i = _
  rw [laneN_pack (by decide) (by decide) _ (by decide), ite_eq_left hi, intToSimdLane_toNat (by decide)]
  unfold diffV diffI nV
  simp only [ite_true]
  rw [simdLaneUInt_lane (by decide), simdLaneUInt_lane (by decide)]
  cases q <;> simp [laneN_shr64 (e := 8) (by decide)]

/-- The signed interpretation of any bounded lane is its unsigned value. -/
theorem signedLane_nonneg {e : Nat} (he : e = 8 ∨ e = 16) (v : BitVec 128) (i : Nat)
    (h : (laneN v e i).toNat < 2 ^ (e-1)) :
    simdLaneSInt e (getSimdLane v e i) = (laneN v e i).toNat := by
  have hok : okE e = true := by rcases he with rfl | rfl <;> decide
  rw [simdLaneSInt_lane hok, BitVec.toInt_eq_msb_cond]
  rcases he with rfl | rfl <;>
    simp only [BitVec.toNat_setWidth, BitVec.msb_eq_decide] <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;>
    split <;> simp_all <;> omega

/-- Signed widening of the outgoing bytes is exact when these bytes are ≤62. -/
theorem sshll_lane (q : Bool) (v : BitVec 128) (i : Nat) (hi : i < 8)
    (h : (laneN v 8 (i + if q then 8 else 0)).toNat ≤ 62) :
    laneN ((evalSimdImmShiftNonZeroExt q false 1#4 0#3 0b10100#5 0 v).toOption.getD 0) 16 i =
      laneN v 8 (i + if q then 8 else 0) := by
  let half := if q then v >>> 64 else (v.truncate 64).zeroExtend 128
  change laneN ((List.range 8).foldl (fun acc j => acc |||
    (intToSimdLane 16 (simdLaneSInt 8 (getSimdLane half 8 j) * 1) <<< (j * 16))) 0#128) 16 i = _
  rw [fold_pack, laneN_pack (by decide) (by decide) _ (by decide), ite_eq_left hi]
  have hh : laneN half 8 i = laneN v 8 (i + if q then 8 else 0) := by
    cases q
    · simp only [half, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [laneN_truncQ (by decide) (by omega), ite_eq_left hi]
    · simp [half, laneN_shr64 (e := 8) (by decide)]
  rw [signedLane_nonneg (.inl rfl) _ _ (by rw [hh]; omega), hh, Int.mul_one,
    intToSimdLane_toNat (by decide), BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

def uqadd (a b : BitVec 128) : BitVec 128 :=
  (evalSimdThreeSameExt true true 1#2 1#5 0 a b).toOption.getD 0

def sqsub (a b : BitVec 128) : BitVec 128 :=
  (evalSimdThreeSameExt true false 1#2 5#5 0 a b).toOption.getD 0

/-- Value of the saturated add at each bounded lane. -/
theorem uqadd_lane (a b : BitVec 128) (i : Nat) (hi : i < 8)
    (ha : (laneN a 16 i).toNat ≤ 1302) (hb : (laneN b 16 i).toNat ≤ 62) :
    (laneN (uqadd a b) 16 i).toNat = (laneN a 16 i).toNat + (laneN b 16 i).toNat := by
  change (laneN (zipSimdLanes true 16 a b (fun x y =>
    aslSat 16 (simdLaneUInt 16 x + simdLaneUInt 16 y) true)) 16 i).toNat = _
  rw [laneN_zip (by decide), ite_eq_left (show i < (if true then 128 else 64) / 16 from hi), simdLaneUInt_lane (by decide), simdLaneUInt_lane (by decide)]
  rw [sad_model_add _ _ (by omega) (by omega)]
  simp only [BitVec.toNat_ofNat, ← Int.natCast_add, Int.toNat_natCast]
  omega

/-- Value of the saturated subtraction at each bounded lane. -/
theorem sqsub_lane (a b : BitVec 128) (i : Nat) (hi : i < 8)
    (ha : (laneN a 16 i).toNat ≤ 1364) (hb : (laneN b 16 i).toNat ≤ 62) :
    laneN (sqsub a b) 16 i = BitVec.ofNat 64 (BitVec.ofInt 16
      ((laneN a 16 i).toNat - ((laneN b 16 i).toNat : Int))).toNat := by
  change laneN (zipSimdLanes true 16 a b (fun x y =>
    aslSat 16 (simdLaneSInt 16 x - simdLaneSInt 16 y) false)) 16 i = _
  rw [laneN_zip (by decide), ite_eq_left (show i < (if true then 128 else 64) / 16 from hi),
    signedLane_nonneg (.inr rfl) _ _ (by omega), signedLane_nonneg (.inr rfl) _ _ (by omega)]
  have he : aslSat 16 ((laneN a 16 i).toNat - ((laneN b 16 i).toNat : Int)) false =
      intToSimdLane 16 ((laneN a 16 i).toNat - ((laneN b 16 i).toNat : Int)) := by
    unfold aslSat aslSignedSat
    simp only [Bool.false_eq_true, ite_false, show (Int.ofNat (1 <<< (16 - 1))) = 32768 by decide]
    split <;> try omega
    split <;> try omega
    rfl
  rw [he, intToSimdLane_toNat (by decide)]

/-- One half of the SAD arithmetic, between the loads and stores. The two
branches use q=false for the lower bytes and q=true for the upper bytes. -/
theorem sad_vector_lane (q : Bool) (h incoming outgoing : BitVec 128)
    (i : Nat) (hi : i < 8) (hh : (laneN h 16 i).toNat ≤ 1302)
    (hin : (laneN incoming 8 (i + if q then 8 else 0)).toNat ≤ 62)
    (hout : (laneN outgoing 8 (i + if q then 8 else 0)).toNat ≤ 62) :
    laneN (sqsub (uqadd h (ushllRes q 8 0 incoming))
      ((evalSimdImmShiftNonZeroExt q false 1#4 0#3 0b10100#5 0 outgoing).toOption.getD 0)) 16 i =
    laneN (zipSimdLanes true 16 h (evalSimdThreeDiff q true 0#2 2#4 0 incoming outgoing)
      (fun a b => a + b)) 16 i := by
  have hw := laneN_ushll (e := 8) (shl := 0) (by decide) (by decide) (by decide) q incoming (i := i) hi
  have hwu : (laneN (ushllRes q 8 0 incoming) 16 i).toNat =
      (laneN incoming 8 (i + if q then 8 else 0)).toNat := by
    rw [hw]; simp
  have hs := sshll_lane q outgoing i hi hout
  have ha := uqadd_lane h (ushllRes q 8 0 incoming) i hi hh (by rw [hwu]; exact hin)
  rw [hwu] at ha
  rw [sqsub_lane _ _ i hi (by omega) (by rw [hs]; exact hout), ha, hs]
  rw [laneN_zip (by decide), ite_eq_left (show i < (if true then 128 else 64) / 16 from hi)]
  rw [BitVec.toNat_add, getSimdLane_laneN (by decide), getSimdLane_laneN (by decide), usubl_lane q incoming outgoing i hi]
  congr 1
  simp only [BitVec.toNat_ofNat, Int.natCast_add, BitVec.toNat_ofInt]
  omega

/-- A concrete updated SAD lane satisfies the horizontal-window invariant
when the outgoing byte and other-window sum form the old lane. This also
establishes absence of unsigned underflow in the mathematical SAD. -/
theorem sad_updated_range (q : Bool) (h incoming outgoing : BitVec 128)
    (i : Nat) (hi : i < 8) (rest window cap : Nat) (hw : 1 ≤ window ∧ window ≤ 21)
    (hc : cap ≤ 31) (hr : rest ≤ (window-1)*62)
    (hin : (laneN incoming 8 (i + if q then 8 else 0)).toNat ≤ 2*cap)
    (hout : (laneN outgoing 8 (i + if q then 8 else 0)).toNat ≤ 2*cap)
    (hh : (laneN h 16 i).toNat = rest + (laneN outgoing 8 (i + if q then 8 else 0)).toNat) :
    let result := laneN (sqsub (uqadd h (ushllRes q 8 0 incoming))
      ((evalSimdImmShiftNonZeroExt q false 1#4 0#3 0b10100#5 0 outgoing).toOption.getD 0)) 16 i
    result.toNat = rest + (laneN incoming 8 (i + if q then 8 else 0)).toNat ∧ result.toNat ≤ 1302 := by
  have hbound : (laneN h 16 i).toNat ≤ 1302 := by omega
  have hbIn : (laneN incoming 8 (i + if q then 8 else 0)).toNat ≤ 62 := by omega
  have hbOut : (laneN outgoing 8 (i + if q then 8 else 0)).toNat ≤ 62 := by omega
  have hwiden := laneN_ushll (e := 8) (shl := 0) (by decide) (by decide) (by decide) q incoming (i := i) hi
  have hwu : (laneN (ushllRes q 8 0 incoming) 16 i).toNat =
      (laneN incoming 8 (i + if q then 8 else 0)).toNat := by rw [hwiden]; simp
  have hsum := uqadd_lane h (ushllRes q 8 0 incoming) i hi hbound (by rw [hwu]; exact hbIn)
  rw [hwu] at hsum
  have hs := sshll_lane q outgoing i hi hbOut
  dsimp only
  rw [sqsub_lane _ _ i hi (by omega) (by rw [hs]; exact hbOut), hsum, hs]
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.natCast_add]
  omega

theorem sad_vector (q : Bool) (h incoming outgoing : BitVec 128)
    (hh : ∀ i, i < 8 → (laneN h 16 i).toNat ≤ 1302)
    (hin : ∀ i, i < 16 → (laneN incoming 8 i).toNat ≤ 62)
    (hout : ∀ i, i < 16 → (laneN outgoing 8 i).toNat ≤ 62) :
    sqsub (uqadd h (ushllRes q 8 0 incoming))
      ((evalSimdImmShiftNonZeroExt q false 1#4 0#3 0b10100#5 0 outgoing).toOption.getD 0) =
    zipSimdLanes true 16 h (evalSimdThreeDiff q true 0#2 2#4 0 incoming outgoing)
      (fun a b => a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hi : j / 16 < 8 := by omega
  have hio : j / 16 + (if q then 8 else 0) < 16 := by cases q <;> simp <;> omega
  have H := sad_vector_lane q h incoming outgoing (j/16) hi (hh _ hi) (hin _ hio) (hout _ hio)
  have H' := congrArg (fun v : BitVec 64 => v.getLsbD (j % 16)) H
  rw [laneN_getLsbD, laneN_getLsbD] at H'
  have he : j % 16 + 16 * (j / 16) = j := by omega
  simpa [he, show j % 16 < 64 by omega, show j % 16 < 16 by omega] using H'

/-- Execute the actual decoded words. The surrounding common instructions
load the four registers before these two straight-line arithmetic slices. -/
def executeWords (words : List (BitVec 32)) (s : Arm64.State) : Arm64.State :=
  words.foldl (fun state w => match Arm64.decode w with
    | some instr => NoCompiler.ISA.AArch64.exec instr state
    | none => state.setStatus (.Exception "decode failure")) s

def originalArithmetic : List (BitVec 32) :=
  [0x2f08a614, 0x6e740e52, 0x6f08a610, 0x6e700e70, 0x0f08a633, 0x4f08a631, 0x4e732e52, 0x4e712e10]

def optimizedArithmetic : List (BitVec 32) :=
  [0x2e312214, 0x6e312210, 0x4e748652, 0x4e708670]

/-- The decoder maps the common byte absolute difference to the expected instruction. -/
theorem uabd_encoding : Arm64.decode 0x6e3074f0#32 =
    some (.simdThreeSame true true 0#2 16#5 14#5 7#5 16#5) := by decide

/-- Projection of the baseline's two updated half vectors, before STP. -/
theorem original_outputs (s : Arm64.State) :
    (executeWords originalArithmetic s).readVReg128 18 =
      sqsub (uqadd (s.readVReg128 18) (ushllRes false 8 0 (s.readVReg128 16)))
        ((evalSimdImmShiftNonZeroExt false false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0) ∧
    (executeWords originalArithmetic s).readVReg128 16 =
      sqsub (uqadd (s.readVReg128 19) (ushllRes true 8 0 (s.readVReg128 16)))
        ((evalSimdImmShiftNonZeroExt true false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0) := by
  constructor <;> rfl

/-- Projection of the replacement's two updated half vectors, before STP. -/
theorem optimized_outputs (s : Arm64.State) :
    (executeWords optimizedArithmetic s).readVReg128 18 =
      zipSimdLanes true 16 (s.readVReg128 18)
        (evalSimdThreeDiff false true 0#2 2#4 0 (s.readVReg128 16) (s.readVReg128 17)) (fun a b => a + b) ∧
    (executeWords optimizedArithmetic s).readVReg128 16 =
      zipSimdLanes true 16 (s.readVReg128 19)
        (evalSimdThreeDiff true true 0#2 2#4 0 (s.readVReg128 16) (s.readVReg128 17)) (fun a b => a + b) := by
  constructor <;> rfl

theorem uqadd_flags (a b : BitVec 128)
    (ha : ∀ i, i < 8 → (laneN a 16 i).toNat ≤ 1302)
    (hb : ∀ i, i < 8 → (laneN b 16 i).toNat ≤ 62) :
    evalSimdThreeSameExtSatFlags true true 1#2 1#5 0 a b = some 0 := by
  change some (if anyZipSimdLane true 16 a b (fun x y => aslSatFlag 16
    (simdLaneUInt 16 x + simdLaneUInt 16 y) true) then fpsrQC else 0#32) = _
  have h : anyZipSimdLane true 16 a b (fun x y => aslSatFlag 16
      (simdLaneUInt 16 x + simdLaneUInt 16 y) true) = false := by
    unfold anyZipSimdLane
    rw [List.any_eq_false]
    intro i hi
    have hi' : i < 8 := by simpa using hi
    simp only [Bool.not_eq_true]
    rw [simdLaneUInt_lane (by decide), simdLaneUInt_lane (by decide)]
    exact (sad_no_saturation _ _ 0 (by have := ha i hi'; omega) (by have := hb i hi'; omega) (by omega)).1
  rw [h]; rfl

theorem sqsub_flags (a b : BitVec 128)
    (ha : ∀ i, i < 8 → (laneN a 16 i).toNat ≤ 1364)
    (hb : ∀ i, i < 8 → (laneN b 16 i).toNat ≤ 62) :
    evalSimdThreeSameExtSatFlags true false 1#2 5#5 0 a b = some 0 := by
  change some (if anyZipSimdLane true 16 a b (fun x y => aslSatFlag 16
    (simdLaneSInt 16 x - simdLaneSInt 16 y) false) then fpsrQC else 0#32) = _
  have h : anyZipSimdLane true 16 a b (fun x y => aslSatFlag 16
      (simdLaneSInt 16 x - simdLaneSInt 16 y) false) = false := by
    unfold anyZipSimdLane
    rw [List.any_eq_false]
    intro i hi
    have hi' : i < 8 := by simpa using hi
    simp only [Bool.not_eq_true]
    rw [signedLane_nonneg (.inr rfl) _ _ (by have := ha i hi'; omega),
      signedLane_nonneg (.inr rfl) _ _ (by have := hb i hi'; omega)]
    simp [aslSatFlag, aslSignedSatFlag]
    have := ha i hi'; have := hb i hi'; omega
  rw [h]; rfl

/-- Register bounds at the arithmetic entry, after UABD and the SAD load. -/
def ArithmeticRanges (s : Arm64.State) : Prop :=
  (∀ i, i < 8 → (laneN (s.readVReg128 18) 16 i).toNat ≤ 1302) ∧
  (∀ i, i < 8 → (laneN (s.readVReg128 19) 16 i).toNat ≤ 1302) ∧
  (∀ i, i < 16 → (laneN (s.readVReg128 16) 8 i).toNat ≤ 62) ∧
  (∀ i, i < 16 → (laneN (s.readVReg128 17) 8 i).toNat ≤ 62)

/-- The actual arithmetic instructions agree on STP's two source registers. -/
theorem arithmetic_outputs (s : Arm64.State) (h : ArithmeticRanges s) :
    (executeWords originalArithmetic s).readVReg128 18 = (executeWords optimizedArithmetic s).readVReg128 18 ∧
    (executeWords originalArithmetic s).readVReg128 16 = (executeWords optimizedArithmetic s).readVReg128 16 := by
  exact ⟨(original_outputs s).1.trans ((sad_vector false _ _ _ h.1 h.2.2.1 h.2.2.2).trans (optimized_outputs s).1.symm),
    (original_outputs s).2.trans ((sad_vector true _ _ _ h.2.1 h.2.2.1 h.2.2.2).trans (optimized_outputs s).2.symm)⟩

/-- All baseline saturation operations preserve the entry FPSR, including an
already-set QC. The replacement performs no saturating operations. -/
theorem arithmetic_flags (s : Arm64.State) (h : ArithmeticRanges s) :
    (executeWords originalArithmetic s).fpsr = s.fpsr ∧
      (executeWords optimizedArithmetic s).fpsr = s.fpsr := by
  have hw (q : Bool) (i : Nat) (hi : i < 8) :
      (laneN (ushllRes q 8 0 (s.readVReg128 16)) 16 i).toNat ≤ 62 := by
    rw [laneN_ushll (e := 8) (shl := 0) (by decide) (by decide) (by decide) q _ hi]
    simp
    apply h.2.2.1
    cases q <;> simp <;> omega
  have hs (q : Bool) (i : Nat) (hi : i < 8) :
      (laneN ((evalSimdImmShiftNonZeroExt q false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0) 16 i).toNat ≤ 62 := by
    have hi' : i + (if q then 8 else 0) < 16 := by cases q <;> simp <;> omega
    rw [sshll_lane q _ i hi (h.2.2.2 _ hi')]
    exact h.2.2.2 _ hi'
  have ha (q : Bool) (a : BitVec 128) (ha : ∀ i, i < 8 → (laneN a 16 i).toNat ≤ 1302)
      (i : Nat) (hi : i < 8) : (laneN (uqadd a (ushllRes q 8 0 (s.readVReg128 16))) 16 i).toNat ≤ 1364 := by
    rw [uqadd_lane _ _ i hi (ha i hi) (hw q i hi)]
    have := ha i hi; have := hw q i hi; omega
  have f1 := uqadd_flags _ _ h.1 (hw false)
  have f2 := uqadd_flags _ _ h.2.1 (hw true)
  have f3 := sqsub_flags _ _ (ha false _ h.1) (hs false)
  have f4 := sqsub_flags _ _ (ha true _ h.2.1) (hs true)
  refine ⟨?_, rfl⟩
  -- The state projection unfolds to the four saturation flag unions.
  change s.fpsr ||| ((evalSimdThreeSameExtSatFlags true true 1#2 1#5 (s.readVReg128 18)
    (s.readVReg128 18) (ushllRes false 8 0 (s.readVReg128 16))).getD 0) |||
    ((evalSimdThreeSameExtSatFlags true true 1#2 1#5 (ushllRes true 8 0 (s.readVReg128 16))
    (s.readVReg128 19) (ushllRes true 8 0 (s.readVReg128 16))).getD 0) |||
    ((evalSimdThreeSameExtSatFlags true false 1#2 5#5 0
      (uqadd (s.readVReg128 18) (ushllRes false 8 0 (s.readVReg128 16)))
      ((evalSimdImmShiftNonZeroExt false false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0)).getD 0) |||
    ((evalSimdThreeSameExtSatFlags true false 1#2 5#5 0
      (uqadd (s.readVReg128 19) (ushllRes true 8 0 (s.readVReg128 16)))
      ((evalSimdImmShiftNonZeroExt true false 1#4 0#3 0b10100#5 0 (s.readVReg128 17)).toOption.getD 0)).getD 0) = s.fpsr
  -- The destination does not enter the flag formulas.
  change s.fpsr ||| (evalSimdThreeSameExtSatFlags true true 1#2 1#5 0 _ _).getD 0 |||
    (evalSimdThreeSameExtSatFlags true true 1#2 1#5 0 _ _).getD 0 |||
    (evalSimdThreeSameExtSatFlags true false 1#2 5#5 0 _ _).getD 0 |||
    (evalSimdThreeSameExtSatFlags true false 1#2 5#5 0 _ _).getD 0 = _
  rw [f1, f2, f3, f4]
  simp

end StereoApprox
