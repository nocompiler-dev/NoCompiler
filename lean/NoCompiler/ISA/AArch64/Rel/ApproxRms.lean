import NoCompiler.ISA.AArch64.Rel.ApproxInfer
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Rel.Approx.Check
import NoCompiler.FP.Sqrt

/-!
CMSIS's `arm_rms_f32`: FCMP's flags on finite operands (`fpCmp_val`, `cmpAtom_B`), the path's
facts about a mean's sign (`nonnegIn`, `negIn`), and the output check `rmsOut` (two square roots
of means within `e`, or one side's `0` against the other's square root: `sqrt_close`,
`|√x − √y| ≤ √|x − y|` in squares). The square root's NaN check (`fcmp s0, s0; b.vs` to a
`sqrtf` call) is decided while exploring: `fpStep` writes its V as the operand's `lt` against
`0` (`sqrtArg`, `FP.fpSqrt32_nan`), which the sign test before it already put on the path.
-/
namespace NoCompiler.ISA.AArch64.Rel.Approx
open NoCompiler.Rel NoCompiler.Rel.Approx
open NoCompiler.ISA.AArch64.Rel (isa cutT cutT_W mskT_getLsbD W_nfSh)

theorem cutT32_bit (ρ : Env) (t : Tm) (k b : Nat) (hb : b < 64) :
    ((cutT 32 t k).W ρ).getLsbD b = (decide (b < 32) && (t.W ρ).getLsbD (b + 32 * k)) := by
  rw [cutT_W ρ (by decide), mskT_getLsbD ρ (by decide) _ b hb, W_nfSh]
  simp only [evalSh, BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm (32 * k) b]

instance : Lanes := ⟨isa, cutT 32, cutT32_bit⟩

end NoCompiler.ISA.AArch64.Rel.Approx

namespace NoCompiler.ISA.AArch64.Rel.ApproxRms
open NoCompiler NoCompiler.FP Arm64 NoCompiler.ISA.AArch64.Rel.Approx

/-- On finite operands, FCMP's flags: N (and N ≠ V, `lt`) is `x < y`, V (unordered) clear. -/
theorem fpCmp_val (fmt : FpFormat) (s : Bool) (a b : BitVec fmt.width) {x y : Rat}
    (ha : fpVal fmt a = some x) (hb : fpVal fmt b = some y) :
    (fpCmp fmt s a b).1.n = decide (x < y) ∧ (fpCmp fmt s a b).1.v = false ∧
      (fpCmp fmt s a b).1.c = !decide (x < y) := by
  have na := fpIsNaN_false fmt a ha
  have nb := fpIsNaN_false fmt b hb
  have hl := fpLt_val fmt a b ha hb
  unfold fpCmp
  simp only [na, nb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases he : fpEq fmt a b = true
  · have := fpEq_fpLt fmt a b he
    simp only [he, ↓reduceIte]
    rw [← hl, this]
    simp
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h; rw [← hl, h]; simp
    · rename_i h; rw [← hl]; simp at h; simp [h]

open NoCompiler.Rel NoCompiler.Rel.Approx NoCompiler.ISA.AArch64.Rel

/-- An FCMP flag as a path atom (`fpStep`'s `fl j`): the flag `j` of comparing `a` with `b`, in
    the specification's precision. -/
def cmpAtom (dbl : Bool) : Tm → Option (Nat × Tm × Tm)
  | .br .bne (.uf k a b _) (.lit 0) =>
    if k % 16 = 6 ∧ (k / 16 % 2 == 1) = dbl then some ((k / 32) / 2, a, b) else none
  | _ => none

/-- On finite operands the atom is `x < y` for `j ∈ {0, 4}` (N, N ≠ V), `¬ x < y` for `j = 2`
    (C), false for `j = 3` (V). -/
def cmpVal (j : Nat) (lt : Bool) : Option Bool :=
  if j == 0 || j == 4 then some lt else if j == 2 then some (!lt) else if j == 3 then some false
  else none

theorem cmpAtom_B {ρ : Env} (hu : ρ.u = fpU) {dbl : Bool} {t a b : Tm} {j : Nat}
    (h : cmpAtom dbl t = some (j, a, b)) {x y : Rat}
    (ha : valW dbl (a.W ρ) = some x) (hb : valW dbl (b.W ρ) = some y) {v : Bool}
    (hv : cmpVal j (decide (x < y)) = some v) : t.B ρ = v := by
  unfold cmpAtom at h
  split at h
  · rename_i k a' b' c'
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨h6, hd⟩ := hk
      show (evalBr .bne (ρ.u k (a'.W ρ) (b'.W ρ) (c'.W ρ)) 0) = v
      rw [hu]
      have hf : fpU k (a'.W ρ) (b'.W ρ) (c'.W ρ) = bool64 (flagOf (if dbl then
          evalFpCmp64 (k / 32 % 2 == 1) (a'.W ρ) (b'.W ρ) else
          evalFpCmp32 (k / 32 % 2 == 1) ((a'.W ρ).truncate 32) ((b'.W ρ).truncate 32)) (k / 32 / 2)) := by
        unfold fpU
        rw [h6, hd]
        rfl
      rw [hf]
      have hps : ∃ ps : Arm64.PState, (if dbl then
          evalFpCmp64 (k / 32 % 2 == 1) (a'.W ρ) (b'.W ρ) else
          evalFpCmp32 (k / 32 % 2 == 1) ((a'.W ρ).truncate 32) ((b'.W ρ).truncate 32)) = ps ∧
          ps.n = decide (x < y) ∧ ps.v = false ∧ ps.c = !decide (x < y) := by
        cases dbl
        · exact ⟨_, rfl, fpCmp_val fpFormat32 _ _ _ ha hb⟩
        · exact ⟨_, rfl, fpCmp_val fpFormat64 _ _ _ ha hb⟩
      obtain ⟨ps, hps, hn, hv0, hc⟩ := hps
      rw [hps]
      unfold cmpVal at hv
      generalize k / 32 / 2 = j at hv ⊢
      have e : ∀ b : Bool, evalBr .bne (bool64 b) 0 = b := by intro b; cases b <;> decide
      rw [e]
      rcases j with _ | _ | _ | _ | _ | j <;> simp at hv <;> cases v <;> simp_all [flagOf]
    · cases h
  · cases h

open NoCompiler.Rel.Approx in
section
/-- Square roots given in squares (`(w - h)² ≤ x ≤ (w + h)²`), the operands within `s²` of each
    other: the roots within `s` plus the two widths (`|√x − √y| ≤ √|x − y|`). -/
theorem sqrt_close {x y wx hx wy hy s : Rat} (hs : 0 ≤ s) (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (px : 0 ≤ wx - hx) (py : 0 ≤ wy - hy)
    (lx : (wx - hx) * (wx - hx) ≤ x) (ux : x ≤ (wx + hx) * (wx + hx))
    (ly : (wy - hy) * (wy - hy) ≤ y) (uy : y ≤ (wy + hy) * (wy + hy))
    (he : (x - y).abs ≤ s * s) : (wx - wy).abs ≤ s + hx + hy := by
  -- one direction, the other by symmetry
  have key : ∀ {a ha b hb : Rat} {X Y : Rat}, 0 ≤ ha → 0 ≤ hb → 0 ≤ a - ha → 0 ≤ b - hb →
      (a - ha) * (a - ha) ≤ X → Y ≤ (b + hb) * (b + hb) → X - Y ≤ s * s → a - b ≤ s + ha + hb := by
    intro a ha b hb X Y h1 h2 h3 h4 h5 h6 h7
    by_cases hpq : a - ha ≤ b + hb
    · grind
    · have hq : 0 ≤ b + hb := by grind
      have d : (a - ha - (b + hb)) * (a - ha - (b + hb)) ≤ s * s := by
        have : (a - ha - (b + hb)) * (a - ha - (b + hb)) ≤
            (a - ha) * (a - ha) - (b + hb) * (b + hb) := by
          have hp : 0 ≤ a - ha - (b + hb) := by grind
          have : (a - ha) * (a - ha) - (b + hb) * (b + hb) - (a - ha - (b + hb)) * (a - ha - (b + hb)) =
              2 * (b + hb) * (a - ha - (b + hb)) := by grind
          have : 0 ≤ 2 * (b + hb) * (a - ha - (b + hb)) :=
            Rat.mul_nonneg (Rat.mul_nonneg (by decide) hq) hp
          grind
        grind
      have hp : 0 ≤ a - ha - (b + hb) := by grind
      have : a - ha - (b + hb) ≤ s := by
        by_cases hc : a - ha - (b + hb) ≤ s
        · exact hc
        have hc' : s < a - ha - (b + hb) := Rat.not_le.1 hc
        have : 0 < (a - ha - (b + hb) - s) * (a - ha - (b + hb) + s) :=
          Rat.mul_pos (by grind) (by grind)
        grind
      grind
  have e1 : x - y ≤ s * s := Rat.le_trans (le_abs _) he
  have e2 : y - x ≤ s * s := by
    have : (x - y).abs = (y - x).abs := by rw [show x - y = -(y - x) by grind, abs_neg']
    rw [this] at he; exact Rat.le_trans (le_abs _) he
  have a1 := key hhx hhy px py lx uy e1
  have a2 := key hhy hhx py px ly ux e2
  rw [abs_le_iff]; constructor <;> grind


/-- The bound of two FSQRTs whose operands lie in `[0, BL]`, `[0, BR]` within `e` of each other. -/
def sqrtLockB (dbl : Bool) (e BL BR : Rat) : Option Rat :=
  let SL := sqHi BL
  let SR := sqHi BR
  let u := uR (fmtOf dbl)
  if 2 * SL ≤ maxFin (fmtOf dbl) ∧ 2 * SR ≤ maxFin (fmtOf dbl) ∧ u ≤ 4 then
    some (sqHi e + u / 8 * (2 * SL + 2 * SR) + u * (2 * SL + 2 * SR) + 2 * etaR (fmtOf dbl))
  else none

theorem sqrtLockB_comm (dbl : Bool) (e a b : Rat) : sqrtLockB dbl e a b = sqrtLockB dbl e b a := by
  unfold sqrtLockB
  dsimp only
  by_cases h : 2 * sqHi a ≤ maxFin (fmtOf dbl) ∧ 2 * sqHi b ≤ maxFin (fmtOf dbl) ∧ uR (fmtOf dbl) ≤ 4
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2⟩]
    congr 1
    grind
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, h'.2.2⟩)]

/-- A square root's width: `w ≤ 2S` when `(w - h)² ≤ x ≤ S²` and `8h ≤ u w`, `u ≤ 4`. -/
theorem w_le {w h x S u : Rat} (hS : 0 ≤ S) (hx : x ≤ S * S) (h0 : 0 ≤ h) (hu : u ≤ 4)
    (h8 : 8 * h ≤ u * w) (hp : 0 ≤ w - h) (hl : (w - h) * (w - h) ≤ x) : w ≤ 2 * S ∧ h ≤ u / 8 * w := by
  have hw : 0 ≤ w := by grind
  have a : w - h ≤ S := by
    by_cases hc : w - h ≤ S
    · exact hc
    have hc' : S < w - h := Rat.not_le.1 hc
    have : 0 < (w - h - S) * (w - h + S) := Rat.mul_pos (by grind) (by grind)
    grind
  have b : h ≤ w / 2 := by
    have := mul_le_mul_l hu hw
    grind
  constructor
  · grind
  · grind

theorem sqrtLock_sound {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {kL kR : Nat} {mL mR bL bR cL cR : Tm}
    {xL xR e BL BR d : Rat} (hsL : sqrtOf dbl kL = true) (hsR : sqrtOf dbl kR = true)
    (hL : valW dbl (mL.W ρ) = some xL) (hR : valW dbl (mR.W ρ) = some xR)
    (hL0 : 0 ≤ xL) (hR0 : 0 ≤ xR) (hLB : xL ≤ BL) (hRB : xR ≤ BR) (he : (xL - xR).abs ≤ e)
    (h : sqrtLockB dbl e BL BR = some d) :
    ∃ rL rR, valW dbl ((Tm.uf kL mL bL cL).W ρ) = some rL ∧
      valW dbl ((Tm.uf kR mR bR cR).W ρ) = some rR ∧ (rL - rR).abs ≤ d := by
  unfold sqrtLockB at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨hmL, hmR, hu4⟩ := hc
    cases h
    obtain ⟨SL0, SL2⟩ := sqHi_spec BL
    obtain ⟨SR0, SR2⟩ := sqHi_spec BR
    obtain ⟨s0, s2⟩ := sqHi_spec e
    obtain ⟨rL, hrL, wL, hhL, h0L, h8L, hpL, hlL, huL, heL⟩ :=
      sqrt_val (b := bL) (c := cL) hu1 hsL hL hL0 SL0 (Rat.le_trans hLB SL2) hmL
    obtain ⟨rR, hrR, wR, hhR, h0R, h8R, hpR, hlR, huR, heR⟩ :=
      sqrt_val (b := bR) (c := cR) hu1 hsR hR hR0 SR0 (Rat.le_trans hRB SR2) hmR
    refine ⟨rL, rR, hrL, hrR, ?_⟩
    have cl := sqrt_close s0 h0L h0R hpL hpR hlL huL hlR huR (Rat.le_trans he s2)
    obtain ⟨wLb, hLb⟩ := w_le SL0 (Rat.le_trans hLB SL2) h0L hu4 h8L hpL hlL
    obtain ⟨wRb, hRb⟩ := w_le SR0 (Rat.le_trans hRB SR2) h0R hu4 h8R hpR hlR
    have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have t1 := abs_sub_tri rL wL rR
    have t2 := abs_sub_tri wL wR rR
    have e2 : (wR - rR).abs = (rR - wR).abs := by
      rw [show wR - rR = -(rR - wR) by grind, abs_neg']
    have m1 := mul_le_mul_l wLb hu0
    have m2 := mul_le_mul_l wRb hu0
    have m3 : uR (fmtOf dbl) / 8 * wL ≤ uR (fmtOf dbl) / 8 * (2 * sqHi BL) :=
      mul_le_mul_l wLb (by grind)
    have m4 : uR (fmtOf dbl) / 8 * wR ≤ uR (fmtOf dbl) / 8 * (2 * sqHi BR) :=
      mul_le_mul_l wRb (by grind)
    grind
  · cases h

/-- One side's output `0` (it skipped the square root: its mean `< 0`), the other `√x` with
    `0 ≤ x ≤ e` (the means within `e`): the same bound with `BL = 0`. -/
theorem sqrtZero_sound {ρ : Env} {dbl : Bool} (hu1 : UfOk1 ρ.u) {kR : Nat} {mR bR cR : Tm}
    {xR e BR d : Rat} (hsR : sqrtOf dbl kR = true) (hR : valW dbl (mR.W ρ) = some xR)
    (hR0 : 0 ≤ xR) (hRB : xR ≤ BR) (he : xR ≤ e) (h : sqrtLockB dbl e 0 BR = some d) :
    ∃ rR, valW dbl ((Tm.uf kR mR bR cR).W ρ) = some rR ∧ (0 - rR).abs ≤ d := by
  unfold sqrtLockB at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨-, hmR, hu4⟩ := hc
    cases h
    obtain ⟨SL0, -⟩ := sqHi_spec 0
    obtain ⟨SR0, SR2⟩ := sqHi_spec BR
    obtain ⟨s0, s2⟩ := sqHi_spec e
    obtain ⟨rR, hrR, wR, hhR, h0R, h8R, hpR, hlR, huR, heR⟩ :=
      sqrt_val (b := bR) (c := cR) hu1 hsR hR hR0 SR0 (Rat.le_trans hRB SR2) hmR
    refine ⟨rR, hrR, ?_⟩
    have he' : ((0 : Rat) - xR).abs ≤ sqHi e * sqHi e := by
      rw [show (0 : Rat) - xR = -xR by grind, abs_neg', abs_of_nonneg hR0]; exact Rat.le_trans he s2
    have cl := sqrt_close (x := 0) (wx := 0) (hx := 0) s0 Rat.le_refl h0R (by grind) hpR (by grind)
      (by grind) hlR huR he'
    obtain ⟨wRb, hRb⟩ := w_le SR0 (Rat.le_trans hRB SR2) h0R hu4 h8R hpR hlR
    have hu0 : 0 ≤ uR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have t2 := abs_sub_tri 0 wR rR
    have e2 : (wR - rR).abs = (rR - wR).abs := by
      rw [show wR - rR = -(rR - wR) by grind, abs_neg']
    have m2 := mul_le_mul_l wRb hu0
    have m4 : uR (fmtOf dbl) / 8 * wR ≤ uR (fmtOf dbl) / 8 * (2 * sqHi BR) :=
      mul_le_mul_l wRb (by grind)
    have m5 : 0 ≤ uR (fmtOf dbl) / 8 * (2 * sqHi 0) := Rat.mul_nonneg (by grind) (by grind)
    have m6 : 0 ≤ uR (fmtOf dbl) * (2 * sqHi 0) := Rat.mul_nonneg hu0 (by grind)
    have hη0 : 0 ≤ etaR (fmtOf dbl) := Rat.le_of_lt (p2_pos _)
    have z : (0 - wR).abs ≤ sqHi e + 0 + hhR := cl
    grind
  · cases h

end

open NoCompiler.Rel.Approx


/-- The path says `m ≥ 0` (`m < 0` false: `fcmp m, #0.0` and `b.lt` not taken). -/
def nonnegIn (dbl : Bool) (P : Path) (m : Tm) : Bool :=
  P.any fun q => !q.2 && match cmpAtom dbl q.1 with
    | some (j, a, b) => (j == 0 || j == 4) && a == m && b == .lit 0
    | none => false

/-- The path says some `m < 0`: that `m`. -/
def negIn (dbl : Bool) (P : Path) : List Tm :=
  P.filterMap fun q => if q.2 then match cmpAtom dbl q.1 with
    | some (j, a, b) => if (j == 0 || j == 4) && b == .lit 0 then some a else none
    | none => none else none

theorem nonnegIn_sound {ρ : Env} (hu : ρ.u = fpU) {dbl : Bool} {P : Path} {m : Tm} {x : Rat}
    (h : nonnegIn dbl P m = true) (hP : P.Holds ρ) (hm : valW dbl (m.W ρ) = some x) : 0 ≤ x := by
  unfold nonnegIn at h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h2, h⟩ := h
  split at h
  · rename_i j a b ha
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hj, rfl⟩, rfl⟩ := h
    have hv : cmpVal j (decide (x < 0)) = some (decide (x < 0)) := by
      rcases hj with rfl | rfl <;> rfl
    have := cmpAtom_B hu ha hm (Approx.valW_zero dbl) hv
    rw [hP q hq, h2] at this
    exact Rat.not_lt.1 (by simpa using this.symm)
  · cases h

theorem negIn_sound {ρ : Env} (hu : ρ.u = fpU) {dbl : Bool} {P : Path} {m : Tm} {x : Rat}
    (h : m ∈ negIn dbl P) (hP : P.Holds ρ) (hm : valW dbl (m.W ρ) = some x) : x < 0 := by
  unfold negIn at h
  obtain ⟨q, hq, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i h2
    split at h
    · rename_i j a b ha
      split at h
      · rename_i hj
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hj
        obtain ⟨hj, rfl⟩ := hj
        have hv : cmpVal j (decide (x < 0)) = some (decide (x < 0)) := by
          rcases hj with rfl | rfl <;> rfl
        have := cmpAtom_B hu ha hm (Approx.valW_zero dbl) hv
        rw [hP q hq, h2] at this
        simpa using this.symm
      · cases h
    · cases h
  · cases h

/-- Two means `mL`, `mR` within `e` (`pairOutD` with `ε := e`), with magnitude bounds, and the
    square-root bound (`sqrtLockB`; `z`: the first side's output `0`, its mean `< 0`). -/
def sqrtPair (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (mL mR : Tm) (z : Bool) (zR : Bool := false) : Bool :=
  match pairNeedD dec S L C P mL mR with
  | some e =>
    pairOutD dec { S with eps := e } L C P mL mR &&
      match magK (loopRng S L C) S.dbl mL, magK (loopRng S L C) S.dbl mR with
      | some BL, some BR =>
        match sqrtLockB S.dbl e (if z then 0 else BL) (if zR then 0 else BR) with
        | some d => decide (d ≤ S.eps)
        | none => false
      | _, _ => false
  | none => false

/-- An output after the loop that is the square root of a mean (CMSIS's `arm_rms_f32`:
    `fcmp s1, #0.0; b.lt` skips it, the output then `0`): both square roots, or one side's `0`
    (the path: its mean `< 0`) against the other's square root (its mean `≥ 0`), the means
    within `e` of each other (`sqrtPair`). -/
def rmsOut0 (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  (proves dec P L.live && remLive dec L P) &&
    match sqrtArgs S.dbl tL, sqrtArgs S.dbl tR with
    | some (_, mL, _, _), some (_, mR, _, _) =>
      nonnegIn S.dbl P mL && nonnegIn S.dbl P mR && sqrtPair dec S L C P (ldRw (zoneLd dec S L C P) mL) (ldRw (zoneLd dec S L C P) mR) false
    | none, some (_, mR, _, _) =>
      eqUnder dec 4 P tL (.lit 0) && nonnegIn S.dbl P mR && (negIn S.dbl P).any fun mL => sqrtPair dec S L C P (ldRw (zoneLd dec S L C P) mL) (ldRw (zoneLd dec S L C P) mR) true
    | some (_, mL, _, _), none =>
      eqUnder dec 4 P tR (.lit 0) && nonnegIn S.dbl P mL && (negIn S.dbl P).any fun mR => sqrtPair dec S L C P (ldRw (zoneLd dec S L C P) mL) (ldRw (zoneLd dec S L C P) mR) false true
    -- both outputs 0 (a negative mean on both sides: the result register's constant)
    | _, _ => eqUnder dec 4 P tL (.lit 0) && eqUnder dec 4 P tR (.lit 0) && decide (0 ≤ S.eps)

theorem sqrtPair_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {mL mR : Tm} {z zR : Bool} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hu : UfSpec ρ.u) (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ)
    (hr : RangesOk ρ S.dbl (loopRng S L C)) (h : sqrtPair dec S L C P mL mR z zR = true) :
    ∃ xL xR e BL BR d, valW S.dbl (mL.W ρ) = some xL ∧ valW S.dbl (mR.W ρ) = some xR ∧
      (xL - xR).abs ≤ e ∧ xL.abs ≤ BL ∧ xR.abs ≤ BR ∧
      sqrtLockB S.dbl e (if z then 0 else BL) (if zR then 0 else BR) = some d ∧ d ≤ S.eps := by
  unfold sqrtPair at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨xL, xR, hxL, hxR, hd⟩ := pairOutD_sound (S := { S with eps := e }) hdec hs hI hu h0 hP h1
    split at h2
    · rename_i BL BR hBL hBR
      obtain ⟨xL', hxL', bL⟩ := magK_sound hr hu.1 hu.2.2 hBL
      obtain ⟨xR', hxR', bR⟩ := magK_sound hr hu.1 hu.2.2 hBR
      rw [hxL] at hxL'; cases hxL'
      rw [hxR] at hxR'; cases hxR'
      split at h2
      · rename_i d hdd
        exact ⟨xL, xR, e, BL, BR, d, hxL, hxR, hd, bL, bR, hdd, by simpa using h2⟩
      · cases h2
    · cases h2
  · cases h

theorem rmsOut0_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hZ : ZInv S L ρ) (hu : UfSpec ρ.u) (hfp : ρ.u = fpU)
    (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ) (h : rmsOut0 dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  unfold rmsOut0 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlive, hrl⟩, h⟩ := h
  obtain ⟨-, -, -, -, -, -, hm, -, hu0, -⟩ := loopStatic_parts hs
  have hc := live_ne hdec hlive hP
  have hcu : L.u ≤ (ρ.w L.c).toNat := by
    cases hrm : L.rem
    · have := left_ge hI.2.1 hrm hu0 hc (remLive_sound hrm hI.2.1 hc); omega
    · exact remLive_le hdec hrl hP hrm
  have hzl := zoneLd_sound (C := C) hdec hP hZ hcu
  have hr := loopRng_ok hI hm (k := L.u) hcu h0
  have hu1 := hu.2.2
  have abs_le : ∀ {x B : Rat}, x.abs ≤ B → x ≤ B := fun h => Rat.le_trans (le_abs _) h
  split at h
  · -- both square roots
    rename_i kL mL bL cL kR mR bR cR hL hR
    obtain ⟨rfl, hsL⟩ := sqrtArgs_eq hL
    obtain ⟨rfl, hsR⟩ := sqrtArgs_eq hR
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨nL, nR⟩, hp⟩ := h
    obtain ⟨xL, xR, e, BL, BR, d, hxL, hxR, he, aL, aR, hd, hde⟩ :=
      sqrtPair_sound hdec hs hI hu h0 hP hr hp
    rw [ldRw_W ρ _ hzl] at hxL hxR
    obtain ⟨rL, rR, h1, h2, h3⟩ := sqrtLock_sound (bL := bL) (cL := cL) (bR := bR) (cR := cR) hu1
      hsL hsR hxL hxR (nonnegIn_sound hfp nL hP hxL) (nonnegIn_sound hfp nR hP hxR)
      (abs_le aL) (abs_le aR) he hd
    exact ⟨rL, rR, h1, h2, Rat.le_trans h3 hde⟩
  · -- the left's output 0
    rename_i kR mR bR cR hL hR
    obtain ⟨rfl, hsR⟩ := sqrtArgs_eq hR
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hz, nR⟩, mL, hmL, hp⟩ := h
    have hz := eqUnder_sound hdec 4 P _ _ hz hP
    obtain ⟨xL, xR, e, BL, BR, d, hxL, hxR, he, -, aR, hd, hde⟩ :=
      sqrtPair_sound hdec hs hI hu h0 hP hr hp
    rw [ldRw_W ρ _ hzl] at hxL hxR
    have hneg := negIn_sound hfp hmL hP hxL
    have hR0 := nonnegIn_sound hfp nR hP hxR
    have hxe : xR ≤ e := by
      have := Rat.le_trans (neg_le_abs _) he; grind
    simp only [ite_true] at hd
    obtain ⟨rR, h2, h3⟩ := sqrtZero_sound (bR := bR) (cR := cR) hu1 hsR hxR hR0 (abs_le aR) hxe hd
    exact ⟨0, rR, by rw [hz]; exact Approx.valW_zero S.dbl, h2, Rat.le_trans h3 hde⟩
  · -- the right's output 0
    rename_i kL mL bL cL hL hR
    obtain ⟨rfl, hsL⟩ := sqrtArgs_eq hL
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨hz, nL⟩, mR, hmR, hp⟩ := h
    have hz := eqUnder_sound hdec 4 P _ _ hz hP
    obtain ⟨xL, xR, e, BL, BR, d, hxL, hxR, he, aL, -, hd, hde⟩ :=
      sqrtPair_sound hdec hs hI hu h0 hP hr hp
    rw [ldRw_W ρ _ hzl] at hxL hxR
    have hneg := negIn_sound hfp hmR hP hxR
    have hL0 := nonnegIn_sound hfp nL hP hxL
    have hxe : xL ≤ e := by
      have := Rat.le_trans (le_abs _) he; grind
    simp only [ite_true, ite_false, Bool.false_eq_true] at hd
    rw [sqrtLockB_comm] at hd
    obtain ⟨rL, h2, h3⟩ := sqrtZero_sound (bR := bL) (cR := cL) hu1 hsL hxL hL0 (abs_le aL) hxe hd
    refine ⟨rL, 0, h2, by rw [hz]; exact Approx.valW_zero S.dbl, ?_⟩
    rw [show rL - 0 = -(0 - rL) by grind, abs_neg']
    exact Rat.le_trans h3 hde
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, he⟩ := h
    have h1 := eqUnder_sound hdec 4 P _ _ h1 hP
    have h2 := eqUnder_sound hdec 4 P _ _ h2 hP
    refine ⟨0, 0, by rw [h1]; exact Approx.valW_zero S.dbl, by rw [h2]; exact Approx.valW_zero S.dbl, ?_⟩
    rw [show (0 : Rat) - 0 = 0 by grind]; exact he

/-- `rmsOut0` (the means compared with the last iteration's elements read through a stack
    frame's slots: `zoneLd`, the remaining elements outside the frame, `ZInv`). -/
def rmsOut (dec : Path → Tm → Option Bool) (S : AFull) (L : ALoop) (C : Cut) (P : Path)
    (tL tR : Tm) : Bool :=
  rmsOut0 dec S L C P tL tR

theorem rmsOut_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {S : AFull}
    {L : ALoop} {C : Cut} {P : Path} {ρ : Env} {tL tR : Tm} (hs : loopStatic S L C = true)
    (hI : LInv S L C ρ) (hZ : ZInv S L ρ) (hu : UfSpec ρ.u) (hfp : ρ.u = fpU)
    (h0 : RangesOk ρ S.dbl S.rng) (hP : P.Holds ρ) (h : rmsOut dec S L C P tL tR = true) :
    ∃ vL vR, valW S.dbl (tL.W ρ) = some vL ∧ valW S.dbl (tR.W ρ) = some vR ∧
      (vL - vR).abs ≤ S.eps := by
  exact rmsOut0_sound hdec hs hI hZ hu hfp h0 hP h

/-- An output's check: `outOk`, or the square root of a mean after the loop (`rmsOut`). -/
def outOkF (dec : Path → Tm → Option Bool) (X : Cert) (S : AFull) (P : Path) (t : Tol) (tL tR : Tm) :
    Bool :=
  outOk dec X S P t tL tR ||
    (decide (0 ≤ t.rel) && decide (S.eps ≤ t.abs)) &&
      match S.loop, X.cuts with
      | some L, C :: _ => rmsOut dec S L C P tL tR
      | _, _ => false

end NoCompiler.ISA.AArch64.Rel.ApproxRms
