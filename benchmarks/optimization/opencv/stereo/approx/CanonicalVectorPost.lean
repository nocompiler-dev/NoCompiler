import CanonicalVectorStore
import CanonicalScalarPost
import CanonicalVectorFrame
import NoCompiler.ISA.AArch64.Rel.SoundVecSat
import NoCompiler.ISA.AArch64.Rel.SoundVecIns

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem read_write (s : Arm64.State) (r d : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 d v).readVReg128 r = if r=d then v else s.readVReg128 r := rfl
private theorem read_advance (s : Arm64.State) (r : BitVec 5) : s.advancePC.readVReg128 r = s.readVReg128 r := rfl
private theorem read_flags (s : Arm64.State) (r : BitVec 5) (v : BitVec 32) : (s.orFpsr v).readVReg128 r = s.readVReg128 r := rfl

def multiply (a b : BitVec 128) := (simdFpThreeSame true true 1#2 27#5 0 a b).1

def fabsDiff (a b : BitVec 128) := (simdFpCompareAbs true 3#2 26#5 a b).1

def compareGE (a b : BitVec 128) := (simdFpCompareAbs true 1#2 28#5 a b).1

def xtnMask (a : BitVec 128) := narrowSimdLanes false 32 0 a id

def low64 (a : BitVec 128) := (a.truncate 64).zeroExtend 128

def bitSelect (mask a b : BitVec 128) := low64 (((a ^^^ b) &&& mask) ^^^ b)

private theorem effect_6efad5ce (s : Arm64.State) : execWords [0x6efad5ce] s = ((s.writeVReg128 14 ((simdFpCompareAbs true 3#2 26#5 (s.readVReg128 14) (s.readVReg128 26)).1)).orFpsr ((simdFpCompareAbs true 3#2 26#5 (s.readVReg128 14) (s.readVReg128 26)).2)).advancePC := by rfl
private theorem read_6efad5ce (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6efad5ce] s).readVReg128 j = if j=14 then (simdFpCompareAbs true 3#2 26#5 (s.readVReg128 14) (s.readVReg128 26)).1 else s.readVReg128 j := by
  rw [effect_6efad5ce,read_advance,read_flags,read_write]

private theorem effect_0e61794a (s : Arm64.State) : execWords [0x0e61794a] s = ((s.writeVReg128 10 ((simdFpCvt64 false false 0 (s.readVReg128 10)).1)).orFpsr ((simdFpCvt64 false false (s.readVReg128 10) (s.readVReg128 10)).2)).advancePC := by rfl
private theorem read_0e61794a (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e61794a] s).readVReg128 j = if j=10 then (simdFpCvt64 false false 0 (s.readVReg128 10)).1 else s.readVReg128 j := by
  rw [effect_0e61794a,read_advance,read_flags,read_write]

private theorem effect_0e6179ad (s : Arm64.State) : execWords [0x0e6179ad] s = ((s.writeVReg128 13 ((simdFpCvt64 false false 0 (s.readVReg128 13)).1)).orFpsr ((simdFpCvt64 false false (s.readVReg128 13) (s.readVReg128 13)).2)).advancePC := by rfl
private theorem read_0e6179ad (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e6179ad] s).readVReg128 j = if j=13 then (simdFpCvt64 false false 0 (s.readVReg128 13)).1 else s.readVReg128 j := by
  rw [effect_0e6179ad,read_advance,read_flags,read_write]

private theorem effect_6e6bdd2b (s : Arm64.State) : execWords [0x6e6bdd2b] s = ((s.writeVReg128 11 ((simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 9) (s.readVReg128 11)).1)).orFpsr ((simdFpThreeSame true true 1#2 27#5 (s.readVReg128 11) (s.readVReg128 9) (s.readVReg128 11)).2)).advancePC := by rfl
private theorem read_6e6bdd2b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6e6bdd2b] s).readVReg128 j = if j=11 then (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 9) (s.readVReg128 11)).1 else s.readVReg128 j := by
  rw [effect_6e6bdd2b,read_advance,read_flags,read_write]

private theorem effect_6e6ee5ee (s : Arm64.State) : execWords [0x6e6ee5ee] s = ((s.writeVReg128 14 ((simdFpCompareAbs true 1#2 28#5 (s.readVReg128 15) (s.readVReg128 14)).1)).orFpsr ((simdFpCompareAbs true 1#2 28#5 (s.readVReg128 15) (s.readVReg128 14)).2)).advancePC := by rfl
private theorem read_6e6ee5ee (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6e6ee5ee] s).readVReg128 j = if j=14 then (simdFpCompareAbs true 1#2 28#5 (s.readVReg128 15) (s.readVReg128 14)).1 else s.readVReg128 j := by
  rw [effect_6e6ee5ee,read_advance,read_flags,read_write]

private theorem effect_0e61696b (s : Arm64.State) : execWords [0x0e61696b] s = ((s.writeVReg128 11 ((simdFpCvt64 false true 0 (s.readVReg128 11)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 11) (s.readVReg128 11)).2)).advancePC := by rfl
private theorem read_0e61696b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e61696b] s).readVReg128 j = if j=11 then (simdFpCvt64 false true 0 (s.readVReg128 11)).1 else s.readVReg128 j := by
  rw [effect_0e61696b,read_advance,read_flags,read_write]

private theorem effect_6e2059ce (s : Arm64.State) : execWords [0x6e2059ce] s = (s.writeVReg128 14 (~~~(s.readVReg128 14))).advancePC := by rfl
private theorem read_6e2059ce (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6e2059ce] s).readVReg128 j = if j=14 then ~~~(s.readVReg128 14) else s.readVReg128 j := by
  rw [effect_6e2059ce,read_advance,read_write]

private theorem effect_0ea129ce (s : Arm64.State) : execWords [0x0ea129ce] s = (s.writeVReg128 14 (xtnMask (s.readVReg128 14))).advancePC := by rfl
private theorem read_0ea129ce (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0ea129ce] s).readVReg128 j = if j=14 then xtnMask (s.readVReg128 14) else s.readVReg128 j := by
  rw [effect_0ea129ce,read_advance,read_write]

private theorem effect_6e6ddd2d (s : Arm64.State) : execWords [0x6e6ddd2d] s = ((s.writeVReg128 13 ((simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 9) (s.readVReg128 13)).1)).orFpsr ((simdFpThreeSame true true 1#2 27#5 (s.readVReg128 13) (s.readVReg128 9) (s.readVReg128 13)).2)).advancePC := by rfl
private theorem read_6e6ddd2d (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6e6ddd2d] s).readVReg128 j = if j=13 then (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 9) (s.readVReg128 13)).1 else s.readVReg128 j := by
  rw [effect_6e6ddd2d,read_advance,read_flags,read_write]

private theorem effect_6e6add29 (s : Arm64.State) : execWords [0x6e6add29] s = ((s.writeVReg128 9 ((simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 9) (s.readVReg128 10)).1)).orFpsr ((simdFpThreeSame true true 1#2 27#5 (s.readVReg128 9) (s.readVReg128 9) (s.readVReg128 10)).2)).advancePC := by rfl
private theorem read_6e6add29 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6e6add29] s).readVReg128 j = if j=9 then (simdFpThreeSame true true 1#2 27#5 0 (s.readVReg128 9) (s.readVReg128 10)).1 else s.readVReg128 j := by
  rw [effect_6e6add29,read_advance,read_flags,read_write]

private theorem effect_0f00044a (s : Arm64.State) : execWords [0x0f00044a] s = (s.writeVReg128 10 (0x0000000200000002)).advancePC := by rfl
private theorem read_0f00044a (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0f00044a] s).readVReg128 j = if j=10 then 0x0000000200000002 else s.readVReg128 j := by
  rw [effect_0f00044a,read_advance,read_write]

private theorem effect_0eae1ddc (s : Arm64.State) : execWords [0x0eae1ddc] s = (s.writeVReg128 28 (low64 ((s.readVReg128 14) ||| (s.readVReg128 14)))).advancePC := by rfl
private theorem read_0eae1ddc (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0eae1ddc] s).readVReg128 j = if j=28 then low64 ((s.readVReg128 14) ||| (s.readVReg128 14)) else s.readVReg128 j := by
  rw [effect_0eae1ddc,read_advance,read_write]

private theorem effect_2e6f1d7c (s : Arm64.State) : execWords [0x2e6f1d7c] s = (s.writeVReg128 28 (bitSelect (s.readVReg128 28) (s.readVReg128 11) (s.readVReg128 15))).advancePC := by rfl
private theorem read_2e6f1d7c (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x2e6f1d7c] s).readVReg128 j = if j=28 then bitSelect (s.readVReg128 28) (s.readVReg128 11) (s.readVReg128 15) else s.readVReg128 j := by
  rw [effect_2e6f1d7c,read_advance,read_write]

private theorem effect_0e61693b (s : Arm64.State) : execWords [0x0e61693b] s = ((s.writeVReg128 27 ((simdFpCvt64 false true 0 (s.readVReg128 9)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 27) (s.readVReg128 9)).2)).advancePC := by rfl
private theorem read_0e61693b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e61693b] s).readVReg128 j = if j=27 then (simdFpCvt64 false true 0 (s.readVReg128 9)).1 else s.readVReg128 j := by
  rw [effect_0e61693b,read_advance,read_flags,read_write]

private theorem effect_0e6169ba (s : Arm64.State) : execWords [0x0e6169ba] s = ((s.writeVReg128 26 ((simdFpCvt64 false true 0 (s.readVReg128 13)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 26) (s.readVReg128 13)).2)).advancePC := by rfl
private theorem read_0e6169ba (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e6169ba] s).readVReg128 j = if j=26 then (simdFpCvt64 false true 0 (s.readVReg128 13)).1 else s.readVReg128 j := by
  rw [effect_0e6169ba,read_advance,read_flags,read_write]

/-- First post-dot slice, immediately after the stack load of the minimum.
It computes the minimum mask, narrows Z, and widens X/Y. -/
def vectorPostFirstWords := (standardVectorWords.drop 33).take 6

theorem vector_post_first (s : Arm64.State) :
    let t := execWords vectorPostFirstWords s
    t.readVReg128 14 = compareGE (s.readVReg128 15) (fabsDiff (s.readVReg128 14) (s.readVReg128 26)) ∧
    t.readVReg128 10 = widen (s.readVReg128 10) ∧
    t.readVReg128 13 = widen (s.readVReg128 13) ∧
    t.readVReg128 11 = narrow (multiply (s.readVReg128 9) (s.readVReg128 11)) ∧
    t.readVReg128 9 = s.readVReg128 9 := by
  simp (config := {decide := true}) only [vectorPostFirstWords,standardVectorWords,List.drop,List.take,exec_cons,
    read_6efad5ce, read_0e61794a, read_0e6179ad, read_6e6bdd2b, read_6e6ee5ee, read_0e61696b, fabsDiff,compareGE,widen,narrow,multiply,ite_true,ite_false]

/-- Second post-dot slice after the sentinel broadcast, up to ST3. -/
def vectorPostLastWords := (standardVectorWords.drop 40).take 9

theorem vector_post_last (s : Arm64.State) :
    let t := execWords vectorPostLastWords s
    t.readVReg128 26 = narrow (multiply (s.readVReg128 9) (s.readVReg128 13)) ∧
    t.readVReg128 27 = narrow (multiply (s.readVReg128 9) (s.readVReg128 10)) ∧
    t.readVReg128 28 = bitSelect (low64 (xtnMask (~~~s.readVReg128 14) ||| xtnMask (~~~s.readVReg128 14)))
      (s.readVReg128 11) (s.readVReg128 15) ∧ t.readVReg128 10 = 0x0000000200000002 := by
  simp (config := {decide := true}) only [vectorPostLastWords,standardVectorWords,List.drop,List.take,exec_cons,
    read_6e2059ce, read_0ea129ce, read_6e6ddd2d, read_6e6add29, read_0f00044a, read_0eae1ddc, read_2e6f1d7c, read_0e61693b, read_0e6169ba, multiply,narrow,ite_true,ite_false]

private theorem lane64_gen (f : Nat → BitVec 64) (i : Nat) (hi : i < 2) :
    lane64 (genSimdLanes true 64 fun j => (f j).zeroExtend 128) i = f i := by
  unfold lane64
  rw [getSimdLane_trunc64 (by decide),laneN_gen (by decide),ite_eq_left (show i < (if true then 128 else 64)/64 from hi),ofNat_zext64]

theorem fabs_diff_lane (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (fabsDiff a b) i = (fpAbsDiff fpFormat64 (lane64 a i) (lane64 b i)).1 := by
  change lane64 (genSimdLanes true 64 fun j => (fpAbsDiff fpFormat64 (lane64 a j) (lane64 b j)).1.zeroExtend 128) i = _
  exact lane64_gen _ i hi

theorem compare_ge_lane (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (compareGE a b) i = (fpCmpGE fpFormat64 (lane64 a i) (lane64 b i)).1 := by
  change lane64 (genSimdLanes true 64 fun j => (fpCmpGE fpFormat64 (lane64 a j) (lane64 b j)).1.zeroExtend 128) i = _
  exact lane64_gen _ i hi

theorem fpCmpGE_ordered (a b : BitVec 64) (ha : fpIsNaN fpFormat64 a=false) (hb : fpIsNaN fpFormat64 b=false) :
    (fpCmpGE fpFormat64 a b).1 = (if fpLt fpFormat64 a b then 0#64 else ~~~0#64) := by
  unfold fpCmpGE fpCmp
  simp only [ha,hb,Bool.false_or,Bool.false_eq_true,ite_false]
  unfold fpEq fpLt
  simp only [ha,hb,Bool.not_false,Bool.true_and]
  unfold fpIsZero fpAbs
  unfold fpFormat64 FpFormat.width at *
  dsimp at *
  bv_decide

private theorem xtn_lane (v : BitVec 128) (i : Nat) (hi : i<2) :
    lane32 (xtnMask v) i = (lane64 v i).truncate 32 := by
  unfold xtnMask lane32 lane64
  rw [getSimdLane_trunc32,laneN_narrow (by decide) false _ _ id (show i<128/32 by omega),ite_eq_left (show i<64/32 by omega)]
  apply BitVec.eq_of_toNat_eq
  simp [hi,BitVec.toNat_setWidth]

private theorem not_lane64 (v : BitVec 128) (i : Nat) (hi : i<2) : lane64 (~~~v) i = ~~~lane64 v i := by
  have H : i=0 ∨ i=1 := by omega
  rcases H with rfl|rfl <;> unfold lane64 getSimdLane <;> bv_decide

private theorem low64_lane (v : BitVec 128) (i : Nat) (hi : i<2) : lane32 (low64 v) i = lane32 v i := by
  have H : i=0 ∨ i=1 := by omega
  rcases H with rfl|rfl <;> unfold low64 lane32 getSimdLane <;> bv_decide

private theorem or_id (v : BitVec 128) : v ||| v = v := by bv_decide

/-- Per-lane BSL semantics for the actual two-lane selection. -/
theorem bit_select_lane (m a b : BitVec 128) (i : Nat) (hi : i<2) :
    lane32 (bitSelect m a b) i = ((lane32 a i ^^^ lane32 b i) &&& lane32 m i) ^^^ lane32 b i := by
  rw [bitSelect,low64_lane _ _ hi]
  have H : i=0 ∨ i=1 := by omega
  rcases H with rfl|rfl <;> unfold lane32 getSimdLane <;> bv_decide

/-- The complement and XTN of FCMGE's all-ones/zero lanes select the
computed Z for nonminimum inputs and the sentinel for minimum inputs. -/
theorem mask_select_lane (mask z sentinel : BitVec 128) (i : Nat) (hi : i<2) (keep : Bool)
    (hm : lane64 mask i = if keep then 0#64 else ~~~0#64) :
    lane32 (bitSelect (low64 (xtnMask (~~~mask) ||| xtnMask (~~~mask))) z sentinel) i =
      if keep then lane32 z i else lane32 sentinel i := by
  rw [bit_select_lane _ _ _ i hi,or_id,low64_lane _ _ hi,xtn_lane _ _ hi,not_lane64 _ _ hi,hm]
  cases keep <;> simp <;> bv_decide

def broadcast64 (v : BitVec 64) := mapSimdLanes true 64 0#128 (fun _ => v.zeroExtend 128 &&& ((1#128 <<< 64)-1#128))
def broadcast32 (v : BitVec 64) := mapSimdLanes false 32 0#128 (fun _ => v.zeroExtend 128 &&& ((1#128 <<< 32)-1#128))

theorem broadcast64_lane (v : BitVec 64) (i : Nat) (hi : i<2) : lane64 (broadcast64 v) i = v := by
  unfold broadcast64 lane64
  rw [getSimdLane_trunc64 (by decide),laneN_mapConst (by decide),ite_eq_left (show i < (if true then 128 else 64)/64 from hi)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ofNat]
  rw [show ((1#128 <<< 64)-1#128).toNat = 2^64-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2^64 < 2^128)),Nat.mod_eq_of_lt v.isLt]

theorem broadcast32_lane (v : BitVec 64) (i : Nat) (hi : i<2) : lane32 (broadcast32 v) i = v.truncate 32 := by
  unfold broadcast32 lane32
  rw [getSimdLane_trunc32,laneN_mapConst (by decide),ite_eq_left (show i < (if false then 128 else 64)/32 from hi)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ofNat]
  rw [show ((1#128 <<< 32)-1#128).toNat = 2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2^64 < 2^128))]
  simp only [Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^32)) (by decide : 2^32 < 2^64)),Nat.mod_mod]

/-- GPR broadcasts used by the measured vector minimum and sentinel paths. -/
theorem vector_epsilon_broadcast (s : Arm64.State) : execWords [0x4e080e0f] s =
    (s.writeVReg128 15 (broadcast64 (s.regs.read 16))).advancePC := rfl

theorem vector_sentinel_broadcast (s : Arm64.State) : execWords [0x0e040e2f] s =
    (s.writeVReg128 15 (broadcast32 (s.regs.read 17))).advancePC := rfl

theorem vector_minimum_load (s : Arm64.State) (ha : checkAddrSPAligned s (.Offset .sp 144#64) = true)
    (hr : s.mem.canRead (s.sp+144#64) 16 = true) : execWords [0x3dc027fa] s =
    (s.writeVReg128 26 (s.mem.read128 (s.sp+144#64))).advancePC := by
  change (if !checkAddrSPAligned s (.Offset .sp 144#64) then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+144#64) 16) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg128 26 (s.mem.read128 (s.sp+144#64))).advancePC) = _
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

def postFirstPairs : List (BitVec 32 × BitVec 5) := [
  (0x6efad5ce,14), (0x0e61794a,10), (0x0e6179ad,13), (0x6e6bdd2b,11), (0x6e6ee5ee,14), (0x0e61696b,11)]

theorem postFirstFrame (s : Arm64.State) : RegisterFrame s (execWords vectorPostFirstWords s) (postFirstPairs.map Prod.snd) 24 := by
  have H := register_frame_seq postFirstPairs s (by
    intro w hw a
    simp only [postFirstPairs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [effect_6efad5ce]; exact register_write_frame _ _ _ _
    · rw [effect_0e61794a]; exact register_write_frame _ _ _ _
    · rw [effect_0e6179ad]; exact register_write_frame _ _ _ _
    · rw [effect_6e6bdd2b]; exact register_write_frame _ _ _ _
    · rw [effect_6e6ee5ee]; exact register_write_frame _ _ _ _
    · rw [effect_0e61696b]; exact register_write_frame _ _ _ _
    )
  rw [show postFirstPairs.map Prod.fst = vectorPostFirstWords by decide] at H
  exact H

def postLastPairs : List (BitVec 32 × BitVec 5) := [
  (0x6e2059ce,14), (0x0ea129ce,14), (0x6e6ddd2d,13), (0x6e6add29,9), (0x0f00044a,10), (0x0eae1ddc,28), (0x2e6f1d7c,28), (0x0e61693b,27), (0x0e6169ba,26)]

theorem postLastFrame (s : Arm64.State) : RegisterFrame s (execWords vectorPostLastWords s) (postLastPairs.map Prod.snd) 36 := by
  have H := register_frame_seq postLastPairs s (by
    intro w hw a
    simp only [postLastPairs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [effect_6e2059ce]; exact register_write_frame_no_flags _ _ _
    · rw [effect_0ea129ce]; exact register_write_frame_no_flags _ _ _
    · rw [effect_6e6ddd2d]; exact register_write_frame _ _ _ _
    · rw [effect_6e6add29]; exact register_write_frame _ _ _ _
    · rw [effect_0f00044a]; exact register_write_frame_no_flags _ _ _
    · rw [effect_0eae1ddc]; exact register_write_frame_no_flags _ _ _
    · rw [effect_2e6f1d7c]; exact register_write_frame_no_flags _ _ _
    · rw [effect_0e61693b]; exact register_write_frame _ _ _ _
    · rw [effect_0e6169ba]; exact register_write_frame _ _ _ _
    )
  rw [show postLastPairs.map Prod.fst = vectorPostLastWords by decide] at H
  exact H

/-- The vector comparison produces the inverted keep-depth mask on the
signed-short disparity grid, with exactly the same minimum predicate. -/
theorem grid_compare_mask (d m : Fin 65536) :
    let a := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
    let b := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
    (fpCmpGE fpFormat64 epsilon64 (fpAbsDiff fpFormat64 a b).1).1 =
      if d ≠ m then 0#64 else ~~~0#64 := by
  dsimp only
  let a := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
  let b := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
  have ha := disparity_grid d
  have hb := disparity_grid m
  have hval : fpVal fpFormat64 epsilon64 = some (1/8388608) := by decide +kernel
  have hbound : (((BitVec.ofNat 16 d.val).toInt : Rat)/16-((BitVec.ofNat 16 m.val).toInt : Rat)/16).abs ≤ maxFin fpFormat64 := by
    have ha0 : -32768 ≤ (BitVec.ofNat 16 d.val).toInt := BitVec.le_toInt _
    have ha1 : (BitVec.ofNat 16 d.val).toInt ≤ 32767 := BitVec.toInt_le
    have hb0 : -32768 ≤ (BitVec.ofNat 16 m.val).toInt := BitVec.le_toInt _
    have hb1 : (BitVec.ofNat 16 m.val).toInt ≤ 32767 := BitVec.toInt_le
    have A := Rat.intCast_le_intCast.mpr ha0
    have A' := Rat.intCast_le_intCast.mpr ha1
    have B := Rat.intCast_le_intCast.mpr hb0
    have B' := Rat.intCast_le_intCast.mpr hb1
    have h : (((BitVec.ofNat 16 d.val).toInt : Rat)/16-((BitVec.ofNat 16 m.val).toInt : Rat)/16).abs ≤ 4096 := by
      rw [abs_le_iff]; constructor <;> grind
    exact Rat.le_trans h (by decide +kernel)
  obtain ⟨r,hr,_⟩ := fpSub_near fpFormat64 (NoCompiler.Rel.Approx.fmtOf_ok true) _ _ ha hb hbound
  have hf : fpVal fpFormat64 (fpAbsDiff fpFormat64 a b).1 = some r.abs := by
    unfold fpAbsDiff
    rw [fpVal_abs]
    change (fpVal fpFormat64 (fpSub fpFormat64 .RNE a b).1).map Rat.abs = _
    change fpVal fpFormat64 (fpSub fpFormat64 .RNE a b).1 = some r at hr
    rw [hr]; rfl
  change (fpCmpGE fpFormat64 epsilon64 (fpAbsDiff fpFormat64 a b).1).1 = _
  rw [fpCmpGE_ordered _ _ (fpIsNaN_false _ _ hval) (fpIsNaN_false _ _ hf)]
  change (if keepDepth a b then 0#64 else ~~~0#64) = _
  rw [grid_minimum_guard d m]
  simp

end StereoApprox.Canonical
