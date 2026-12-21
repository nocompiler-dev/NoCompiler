import CanonicalCallerGuard
import CanonicalFastRun
import RowBody
import NoCompiler.ISA.AArch64.Rel.SoundVecShift

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row NoCompiler.FP
set_option maxHeartbeats 2000000

def lane16 (v : BitVec 128) (i : Nat) := (getSimdLane v 16 i).truncate 16

theorem ucvtf32_lane (v : BitVec 128) (i : Nat) (hi : i<4) :
    lane32 (simdIntToFp true true false v).1 i = evalIntToFp32_32 true (lane32 v i) := by
  change lane32 (genSimdLanes true 32 fun j => (evalIntToFp32_32 true (lane32 v j)).zeroExtend 128) i = _
  unfold lane32
  rw [getSimdLane_trunc32,laneN_gen (by decide),ite_eq_left (show i < (if true then 128 else 64)/32 from hi),ofNat_zext32]
  simp

theorem ucvtf64_lane (v : BitVec 128) (i : Nat) (hi : i<2) :
    lane64 (simdIntToFp true true true v).1 i = evalIntToFp64_64 true (lane64 v i) := by
  change lane64 (genSimdLanes true 64 fun j => (evalIntToFp64_64 true (lane64 v j)).zeroExtend 128) i = _
  unfold lane64
  rw [getSimdLane_trunc64 (by decide),laneN_gen (by decide),ite_eq_left (show i < (if true then 128 else 64)/64 from hi),ofNat_zext64]

/-- The vector unsigned widening and conversion agrees with the exact
minimum-comparison input on the admitted signed-short range. -/
theorem caller_vector_unsigned_conversion : ∀ d : Fin 65536,
    16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
    evalIntToFp64_64 true (((BitVec.ofNat 16 d.val).signExtend 32).zeroExtend 64) =
      signedDisparity64 (BitVec.ofNat 16 d.val) := by
  native_decide

#print axioms caller_vector_unsigned_conversion
theorem ushll32_lane (q : Bool) (v : BitVec 128) (i : Nat) (hi : i<2) :
    lane64 (ushllRes q 32 0 v) i = (lane32 v (i+(if q then 2 else 0))).zeroExtend 64 := by
  unfold lane64 lane32
  rw [getSimdLane_trunc64 (by decide), laneN_ushll (by decide) (by decide) (by decide) q v (by simpa using hi)]
  simp only [Nat.pow_zero,Nat.mul_one]
  rw [getSimdLane_trunc32]
  have H := laneN_lt v (show 32≤64 by decide) (i+if q then 64/32 else 0)
  have E (a : BitVec 64) (ha : a.toNat < 2^32) : BitVec.ofNat 64 a.toNat = (a.truncate 32).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt a.isLt]
  exact E _ H

#print axioms ushll32_lane

private theorem mask32 (x : BitVec 32) : x.zeroExtend 128 &&& ((1#128 <<< 32)-1#128)=x.zeroExtend 128 := by bv_decide

theorem sshll16_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x0f10a444] s).readVReg128 4) i =
      (lane16 (s.readVReg128 2) i).signExtend 32 := by
  let v := s.readVReg128 2
  have L (x : BitVec 16) : intToSimdLane 32 (simdLaneSInt 16 (x.zeroExtend 128)) =
      (x.signExtend 32).zeroExtend 128 := by
    have H : ∀ d : Fin 65536, intToSimdLane 32 (simdLaneSInt 16 ((BitVec.ofNat 16 d.val).zeroExtend 128)) =
      ((BitVec.ofNat 16 d.val).signExtend 32).zeroExtend 128 := by native_decide
    simpa using H ⟨x.toNat,x.isLt⟩
  have K (j : Nat) (hj : j<4) :
      getSimdLane ((v.truncate 64).zeroExtend 128) 16 j = (lane16 v j).zeroExtend 128 := by
    have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;> unfold lane16 getSimdLane <;> bv_decide
  let f := fun j => (lane16 v j).signExtend 32
  have E : (execWords [0x0f10a444] s).readVReg128 4 = genSimdLanes true 32 (fun j => (f j).zeroExtend 128) := by
    change (List.range 4).foldl (fun acc j => acc ||| (intToSimdLane 32
      (simdLaneSInt 16 (getSimdLane ((v.truncate 64).zeroExtend 128) 16 j) * Int.ofNat (1 <<< 0)) <<< (j*32))) 0#128 = _
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [K 0 (by decide),K 1 (by decide),K 2 (by decide),K 3 (by decide)]
    simp only [Nat.shiftLeft_zero,show Int.ofNat 1 = (1 : Int) by rfl,Int.mul_one,L,List.range_zero,List.foldl_nil]
    unfold genSimdLanes
    simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.forIn_pure_yield_eq_foldl,bind_pure,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
    change _ = (List.range' 0 4).foldl (fun acc j => acc ||| (((f j).zeroExtend 128 &&& ((1#128 <<< 32)-1#128)) <<< (j*32))) 0#128
    unfold f
    simp only [List.range'_succ,List.foldl_cons,List.foldl_nil,List.range'_zero]
    simp only [mask32]
  rw [E]
  unfold lane32
  rw [getSimdLane_trunc32,laneN_gen (by decide),ite_eq_left (show i<(if true then 128 else 64)/32 from hi),ofNat_zext32]
  simp [f]
  rfl

#print axioms sshll16_lane

theorem fcmeq64_lane (a b : BitVec 128) (i : Nat) (hi : i<2) :
    lane64 (simdFpCompareEq true true a b).1 i =
      if fpEq64 (lane64 a i) (lane64 b i) then ~~~0#64 else 0#64 := by
  change lane64 (genSimdLanes true 64 fun j => ((fpCmpEQ fpFormat64 (lane64 a j) (lane64 b j)).1).zeroExtend 128) i = _
  unfold lane64
  rw [getSimdLane_trunc64 (by decide),laneN_gen (by decide),
    ite_eq_left (show i<(if true then 128 else 64)/64 from hi)]
  let x : BitVec 64 := (fpCmpEQ fpFormat64 (lane64 a i) (lane64 b i)).1
  change BitVec.ofNat 64 ((x.zeroExtend 128).toNat % 2^64) = _
  rw [ofNat_zext64]
  rfl

theorem vector_minimum_mask (d m : Fin 65536)
    (hl : 16 ≤ (BitVec.ofNat 16 d.val).toInt)
    (hu : (BitVec.ofNat 16 d.val).toInt ≤ 4096) :
    (fpCmpEQ fpFormat64 (signedDisparity64 (BitVec.ofNat 16 m.val))
      (evalIntToFp64_64 true (((BitVec.ofNat 16 d.val).signExtend 32).zeroExtend 64))).1 =
      if d=m then ~~~0#64 else 0#64 := by
  rw [caller_vector_unsigned_conversion d hl hu]
  change (if fpEq64 (signedDisparity64 (BitVec.ofNat 16 m.val))
    (signedDisparity64 (BitVec.ofNat 16 d.val)) then ~~~0#64 else 0#64)=_
  rw [caller_minimum_compare]
  by_cases h : d=m <;> simp [h]

#print axioms vector_minimum_mask

theorem add16_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane16 ((execWords [0x0e6b8442] s).readVReg128 2) i =
      lane16 (s.readVReg128 2) i + lane16 (s.readVReg128 11) i := by
  change lane16 (zipSimdLanes false 16 (s.readVReg128 2) (s.readVReg128 11) (fun a b => a+b)) i = _
  have H (a b : BitVec 128) (j : Nat) (hj : j<4) :
      lane16 (zipSimdLanes false 16 a b (fun x y => x+y)) j = lane16 a j+lane16 b j := by
    have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;>
      unfold lane16 getSimdLane <;>
      rw [zip_eq_pack] <;>
      unfold pack packStep <;>
      rw [show List.range' 0 ((if false then 128 else 64)/16) = [0,1,2,3] by decide] <;>
      simp only [List.foldl_cons,List.foldl_nil,getSimdLane,lmask] <;>
      bv_decide
  exact H _ _ i hi

theorem cmhi16_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane16 ((execWords [0x2e623582] s).readVReg128 2) i =
      if lane16 (s.readVReg128 2) i < lane16 (s.readVReg128 12) i then ~~~0#16 else 0#16 := by
  change lane16 (zipSimdLanes false 16 (s.readVReg128 12) (s.readVReg128 2)
    (fun a b => if BitVec.ult b a then 0xffff#128 else 0#128)) i = _
  have H (a b : BitVec 128) (j : Nat) (hj : j<4) :
      lane16 (zipSimdLanes false 16 a b (fun x y => if BitVec.ult y x then 0xffff#128 else 0#128)) j =
        if lane16 b j < lane16 a j then ~~~0#16 else 0#16 := by
    have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;>
      unfold lane16 getSimdLane <;>
      rw [zip_eq_pack] <;>
      unfold pack packStep <;>
      rw [show List.range' 0 ((if false then 128 else 64)/16) = [0,1,2,3] by decide] <;>
      simp only [List.foldl_cons,List.foldl_nil,getSimdLane,lmask] <;>
      bv_decide
  exact H _ _ i hi

#print axioms add16_lane
#print axioms cmhi16_lane

theorem uzp1_mask_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4e8718c6] s).readVReg128 6) i =
      if i<2 then (lane64 (s.readVReg128 6) i).truncate 32
      else (lane64 (s.readVReg128 7) (i-2)).truncate 32 := by
  have H (a b : BitVec 128) (j : Nat) (hj : j<4) :
      lane32 ((0#128 ||| getSimdLane a 32 0 ||| (getSimdLane b 32 0 <<< 64)) |||
        (getSimdLane a 32 2 <<< 32) ||| (getSimdLane b 32 2 <<< 96)) j =
        if j<2 then (lane64 a j).truncate 32 else (lane64 b (j-2)).truncate 32 := by
    have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;>
      unfold lane32 lane64 getSimdLane <;> bv_decide
  have E : (execWords [0x4e8718c6] s).readVReg128 6 =
      (List.range' 0 2).foldl (fun acc j => acc |||
        (getSimdLane (s.readVReg128 6) 32 (2*j) <<< (j*32)) |||
        (getSimdLane (s.readVReg128 7) 32 (2*j) <<< ((2+j)*32))) 0#128 := by
    change (Id.run (do
      let mut acc : BitVec 128 := 0
      for j in [0:2] do
        acc := acc ||| (getSimdLane (s.readVReg128 6) 32 (2*j) <<< (j*32))
        acc := acc ||| (getSimdLane (s.readVReg128 7) 32 (2*j) <<< ((2+j)*32))
      return acc)) = _
    simp [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  rw [E,show List.range' 0 2=[0,1] by decide]
  simp only [List.foldl_cons,List.foldl_nil,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.reduceAdd,Nat.reduceMul,BitVec.shiftLeft_zero]

  exact H (s.readVReg128 6) (s.readVReg128 7) i hi

theorem bic_mask_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4e661c42] s).readVReg128 2) i =
      lane32 (s.readVReg128 2) i &&& ~~~lane32 (s.readVReg128 6) i := by
  have H (a b : BitVec 128) (j : Nat) (hj : j<4) :
      lane32 (a &&& ~~~b) j = lane32 a j &&& ~~~lane32 b j := by
    have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;> unfold lane32 getSimdLane <;> bv_decide
  exact H _ _ i hi

theorem bsl_mask_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x6e731c82] s).readVReg128 2) i =
      (((lane32 (s.readVReg128 4) i ^^^ lane32 (s.readVReg128 19) i) &&&
        lane32 (s.readVReg128 2) i) ^^^ lane32 (s.readVReg128 19) i) := by
  have H (a b m : BitVec 128) (j : Nat) (hj : j<4) :
      lane32 (((a ^^^ b) &&& m) ^^^ b) j =
        (((lane32 a j ^^^ lane32 b j) &&& lane32 m j) ^^^ lane32 b j) := by
    have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;> unfold lane32 getSimdLane <;> bv_decide
  exact H _ _ _ i hi

#print axioms uzp1_mask_lane
#print axioms bic_mask_lane
#print axioms bsl_mask_lane

/-- Exact result of the range mask, minimum mask and bitwise select for
one lane. The FP product is only required on the admitted range. -/
theorem vector_w_select (d m : Fin 65536) (range eqMask product : BitVec 32)
    (hr : range = if BitVec.ofNat 16 d.val - 16#16 < 4081#16 then ~~~0#32 else 0#32)
    (he : 16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      eqMask = if d=m then ~~~0#32 else 0#32)
    (hp : 16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      product = specializedDenominator32 (BitVec.ofNat 16 d.val)) :
    (((product ^^^ 0x41200000#32) &&& (range &&& ~~~eqMask)) ^^^ 0x41200000#32) =
      fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  have T (a : BitVec 16) : ((a.signExtend 32-16#32).truncate 16)=a-16#16 := by bv_decide
  have R := caller_w_range d
  rw [T] at R
  have E : (BitVec.ofNat 16 d.val - 16#16 < 4081#16) ↔
      (16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096) := by
    exact decide_eq_decide.mp R
  rw [hr]
  unfold fastPreW admittedDisparity
  by_cases h : 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096
  · rw [ite_eq_left (E.mpr h),he h.1 h.2,hp h.1 h.2]
    have D : BitVec.ofNat 16 d.val = BitVec.ofNat 16 m.val ↔ d=m := by
      constructor
      · intro e
        apply Fin.ext
        simpa [Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt m.isLt] using congrArg BitVec.toNat e
      · intro e; rw [e]
    by_cases hd : d=m
    · rw [ite_eq_left hd]
      simp [D,hd]
    · rw [ite_eq_right hd]
      rw [ite_eq_left (show 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096 ∧ BitVec.ofNat 16 d.val ≠ BitVec.ofNat 16 m.val from ⟨h.1,h.2,fun e => hd (D.mp e)⟩)]
      have H (v : BitVec 32) : ((v ^^^ 0x41200000#32) &&& (~~~0#32 &&& ~~~0#32)) ^^^ 0x41200000#32 = v := by bv_decide
      exact H _
  · rw [ite_eq_right (fun e => h (E.mp e))]
    have H : ¬ admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := fun e => h ⟨e.1,e.2.1⟩
    rw [ite_eq_right H]
    simp

#print axioms vector_w_select

private theorem sshll16_generic (v : BitVec 128) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x0f10a444] ((default : Arm64.State).writeVReg128 2 v)).readVReg128 4) i =
      (lane16 v i).signExtend 32 := sshll16_lane _ i hi

/-- The same widening operation with a different source and destination. -/
theorem sshll16_other (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x0f10a465] s).readVReg128 5) i =
      (lane16 (s.readVReg128 3) i).signExtend 32 := by
  exact sshll16_generic (s.readVReg128 3) i hi

theorem sshll16_mask (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x0f10a442] s).readVReg128 2) i =
      (lane16 (s.readVReg128 2) i).signExtend 32 := sshll16_generic _ i hi

theorem ushll32_low (s : Arm64.State) (i : Nat) (hi : i<2) :
    lane64 ((execWords [0x2f20a486] s).readVReg128 6) i =
      (lane32 (s.readVReg128 4) i).zeroExtend 64 := by
  exact ushll32_lane false _ i hi

theorem ushll32_high (s : Arm64.State) (i : Nat) (hi : i<2) :
    lane64 ((execWords [0x6f20a487] s).readVReg128 7) i =
      (lane32 (s.readVReg128 4) (i+2)).zeroExtend 64 := by
  exact ushll32_lane true _ i hi

#print axioms sshll16_other
#print axioms ushll32_high

theorem vector_range_prefix (s : Arm64.State) (i : Nat) (hi : i<4)
    (hc : lane16 (s.readVReg128 11) i = 0xfff0#16)
    (hr : lane16 (s.readVReg128 12) i = 4081#16) :
    lane16 ((execWords [0x0e6b8442,0x2e623582] s).readVReg128 2) i =
      if lane16 (s.readVReg128 2) i-16#16 < 4081#16 then ~~~0#16 else 0#16 := by
  let a := execWords [0x0e6b8442] s
  rw [exec_cons,cmhi16_lane _ _ hi]
  change (if lane16 (a.readVReg128 2) i < lane16 (a.readVReg128 12) i then _ else _) = _
  rw [show a.readVReg128 12=s.readVReg128 12 by rfl,hr,add16_lane s i hi,hc]
  have H (x : BitVec 16) : x+0xfff0#16=x-16#16 := by bv_decide
  rw [H]

theorem vector_range_widen (s : Arm64.State) (i : Nat) (hi : i<4)
    (hc : lane16 (s.readVReg128 11) i = 0xfff0#16)
    (hr : lane16 (s.readVReg128 12) i = 4081#16) :
    lane32 ((execWords [0x0e6b8442,0x2e623582,0x0f10a442] s).readVReg128 2) i =
      if lane16 (s.readVReg128 2) i-16#16 < 4081#16 then ~~~0#32 else 0#32 := by
  let a := execWords [0x0e6b8442,0x2e623582] s
  change lane32 ((execWords [0x0f10a442] a).readVReg128 2) i = _
  rw [sshll16_mask _ _ hi,vector_range_prefix s i hi hc hr]
  split <;> rfl

#print axioms vector_range_widen

theorem vector_min_low (s : Arm64.State) (i : Nat) (hi : i<2) :
    lane64 ((execWords [0x2f20a486,0x6e61d8c6,0x4e66e426] s).readVReg128 6) i =
      (fpCmpEQ fpFormat64 (lane64 (s.readVReg128 1) i)
        (evalIntToFp64_64 true ((lane32 (s.readVReg128 4) i).zeroExtend 64))).1 := by
  let a := execWords [0x2f20a486] s
  let b := execWords [0x6e61d8c6] a
  change lane64 (simdFpCompareEq true true (b.readVReg128 1) (b.readVReg128 6)).1 i = _
  rw [fcmeq64_lane _ _ i hi]
  have E : b.readVReg128 1=s.readVReg128 1 := rfl
  have F : b.readVReg128 6=(simdIntToFp true true true (a.readVReg128 6)).1 := rfl
  rw [E,F,ucvtf64_lane _ i hi,ushll32_low _ i hi]
  rfl

theorem vector_min_high (s : Arm64.State) (i : Nat) (hi : i<2) :
    lane64 ((execWords [0x6f20a487,0x6e61d8e7,0x4e67e427] s).readVReg128 7) i =
      (fpCmpEQ fpFormat64 (lane64 (s.readVReg128 1) i)
        (evalIntToFp64_64 true ((lane32 (s.readVReg128 4) (i+2)).zeroExtend 64))).1 := by
  let a := execWords [0x6f20a487] s
  let b := execWords [0x6e61d8e7] a
  change lane64 (simdFpCompareEq true true (b.readVReg128 1) (b.readVReg128 7)).1 i = _
  rw [fcmeq64_lane _ _ i hi]
  have E : b.readVReg128 1=s.readVReg128 1 := rfl
  have F : b.readVReg128 7=(simdIntToFp true true true (a.readVReg128 7)).1 := rfl
  rw [E,F,ucvtf64_lane _ i hi,ushll32_high _ i hi]
  rfl

#print axioms vector_min_low
#print axioms vector_min_high

theorem vector_w_product (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x6e21d884,0x6e32dc84] s).readVReg128 4) i =
      fpMul32 (evalIntToFp32_32 true (lane32 (s.readVReg128 4) i)) (lane32 (s.readVReg128 18) i) := by
  let a := execWords [0x6e21d884] s
  change lane32 (simdFpThreeSame true true 0#2 27#5 0 (a.readVReg128 4) (a.readVReg128 18)).1 i = _
  rw [mul32_lane _ _ i hi]
  have E : a.readVReg128 18=s.readVReg128 18 := rfl
  have F : a.readVReg128 4=(simdIntToFp true true false (s.readVReg128 4)).1 := rfl
  rw [E,F,ucvtf32_lane _ i hi]
  rfl

#print axioms vector_w_product

theorem vector_w_final_select (s : Arm64.State) (i : Nat) (hi : i<4)
    (d m : Fin 65536)
    (hr : lane32 (s.readVReg128 2) i =
      if BitVec.ofNat 16 d.val - 16#16 < 4081#16 then ~~~0#32 else 0#32)
    (he : 16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      lane32 (s.readVReg128 6) i = if d=m then ~~~0#32 else 0#32)
    (hp : 16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      lane32 (s.readVReg128 4) i = specializedDenominator32 (BitVec.ofNat 16 d.val))
    (hh : lane32 (s.readVReg128 19) i=0x41200000#32) :
    lane32 ((execWords [0x4e661c42,0x6e731c82] s).readVReg128 2) i =
      fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  rw [exec_cons,bsl_mask_lane _ i hi]
  let a := execWords [0x4e661c42] s
  change (((lane32 (a.readVReg128 4) i ^^^ lane32 (a.readVReg128 19) i) &&&
    lane32 (a.readVReg128 2) i) ^^^ lane32 (a.readVReg128 19) i) = _
  rw [show a.readVReg128 4=s.readVReg128 4 by rfl,show a.readVReg128 19=s.readVReg128 19 by rfl,hh]
  rw [bic_mask_lane s i hi]
  exact vector_w_select d m _ _ _ hr he hp

#print axioms vector_w_final_select

end StereoApprox.Canonical
