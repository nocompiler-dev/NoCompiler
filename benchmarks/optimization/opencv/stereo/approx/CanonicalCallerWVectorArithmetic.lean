import CanonicalCallerWLanes

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row NoCompiler.FP
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem min_pack_cut (s a b c d e f t : Arm64.State)
    (ha : a=execWords [0x2f20a486] s)
    (hb : b=execWords [0x6e61d8c6] a)
    (hc : c=execWords [0x6f20a487] b)
    (hd : d=execWords [0x6e61d8e7] c)
    (he : e=execWords [0x4e67e427] d)
    (hf : f=execWords [0x4e66e426] e)
    (ht : t=execWords [0x4e8718c6] f)
    (i : Nat) (hi : i<4) (ds : Nat → Fin 65536) (m : Fin 65536)
    (hmin : ∀ j<2, lane64 (s.readVReg128 1) j = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hv : ∀ j<4, lane32 (s.readVReg128 4) j = (BitVec.ofNat 16 (ds j).val).signExtend 32)
    (hl : 16 ≤ (BitVec.ofNat 16 (ds i).val).toInt)
    (hu : (BitVec.ofNat 16 (ds i).val).toInt ≤ 4096) :
    lane32 (t.readVReg128 6) i=if ds i=m then ~~~0#32 else 0#32 := by
  have A : a.readVReg128 1=s.readVReg128 1 ∧ a.readVReg128 4=s.readVReg128 4 ∧
      a.readVReg128 6=ushllRes false 32 0 (s.readVReg128 4) := by rw [ha]; exact ⟨rfl,rfl,rfl⟩
  have B : b.readVReg128 1=a.readVReg128 1 ∧ b.readVReg128 4=a.readVReg128 4 ∧
      b.readVReg128 6=(simdIntToFp true true true (a.readVReg128 6)).1 := by rw [hb]; exact ⟨rfl,rfl,rfl⟩
  have C : c.readVReg128 1=b.readVReg128 1 ∧ c.readVReg128 6=b.readVReg128 6 ∧
      c.readVReg128 7=ushllRes true 32 0 (b.readVReg128 4) := by rw [hc]; exact ⟨rfl,rfl,rfl⟩
  have D : d.readVReg128 1=c.readVReg128 1 ∧ d.readVReg128 6=c.readVReg128 6 ∧
      d.readVReg128 7=(simdIntToFp true true true (c.readVReg128 7)).1 := by rw [hd]; exact ⟨rfl,rfl,rfl⟩
  have E : e.readVReg128 1=d.readVReg128 1 ∧ e.readVReg128 6=d.readVReg128 6 ∧
      e.readVReg128 7=(simdFpCompareEq true true (d.readVReg128 1) (d.readVReg128 7)).1 := by rw [he]; exact ⟨rfl,rfl,rfl⟩
  have F : f.readVReg128 7=e.readVReg128 7 ∧
      f.readVReg128 6=(simdFpCompareEq true true (e.readVReg128 1) (e.readVReg128 6)).1 := by rw [hf]; exact ⟨rfl,rfl⟩
  have T : lane32 (t.readVReg128 6) i =
      if i<2 then (lane64 (f.readVReg128 6) i).truncate 32
      else (lane64 (f.readVReg128 7) (i-2)).truncate 32 := by rw [ht]; exact uzp1_mask_lane f i hi
  rw [T]
  by_cases h : i<2
  · rw [ite_eq_left h,F.2,E.1,D.1,C.1,B.1,A.1,E.2.1,D.2.1,C.2.1,B.2.2,A.2.2,fcmeq64_lane _ _ i h,
      ucvtf64_lane _ i h,ushll32_lane false _ i h,hmin i h]
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
    rw [hv i hi]
    have H := vector_minimum_mask (ds i) m hl hu
    change (if fpEq64 _ _ then ~~~0#64 else 0#64)=_ at H
    rw [H]
    split <;> rfl
  · rw [ite_eq_right h,F.1,E.2.2,D.1,C.1,B.1,A.1,D.2.2,C.2.2,B.2.1,A.2.1,
      fcmeq64_lane _ _ (i-2) (by omega),ucvtf64_lane _ (i-2) (by omega),ushll32_lane true _ (i-2) (by omega),hmin (i-2) (by omega)]
    simp only [ite_true]
    rw [show i-2+2=i by omega,hv i hi]
    have H := vector_minimum_mask (ds i) m hl hu
    change (if fpEq64 _ _ then ~~~0#64 else 0#64)=_ at H
    rw [H]
    split <;> rfl

theorem vector_min_pack (s : Arm64.State) (i : Nat) (hi : i<4)
    (ds : Nat → Fin 65536) (m : Fin 65536)
    (hmin : ∀ j<2, lane64 (s.readVReg128 1) j = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hv : ∀ j<4, lane32 (s.readVReg128 4) j = (BitVec.ofNat 16 (ds j).val).signExtend 32)
    (hl : 16 ≤ (BitVec.ofNat 16 (ds i).val).toInt)
    (hu : (BitVec.ofNat 16 (ds i).val).toInt ≤ 4096) :
    lane32 ((execWords [0x2f20a486,0x6e61d8c6,0x6f20a487,0x6e61d8e7,0x4e67e427,0x4e66e426,0x4e8718c6] s).readVReg128 6) i =
      if ds i=m then ~~~0#32 else 0#32 := by
  let a := execWords [0x2f20a486] s
  let b := execWords [0x6e61d8c6] a
  let c := execWords [0x6f20a487] b
  let d := execWords [0x6e61d8e7] c
  let e := execWords [0x4e67e427] d
  let f := execWords [0x4e66e426] e
  let t := execWords [0x4e8718c6] f
  have R := min_pack_cut s a b c d e f t rfl rfl rfl rfl rfl rfl rfl i hi ds m hmin hv hl hu
  simp only [exec_cons]
  exact R

#print axioms vector_min_pack

theorem uzp1_mask_high_lane (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4e911a07] s).readVReg128 7) i =
      if i<2 then (lane64 (s.readVReg128 16) i).truncate 32
      else (lane64 (s.readVReg128 17) (i-2)).truncate 32 := by
  let a := ((default : Arm64.State).writeVReg128 6 (s.readVReg128 16)).writeVReg128 7 (s.readVReg128 17)
  exact uzp1_mask_lane a i hi

private theorem min_pack_high_cut (s a b c d e f t : Arm64.State)
    (ha : a=execWords [0x2f20a4b0] s)
    (hb : b=execWords [0x6e61da10] a)
    (hc : c=execWords [0x6f20a4b1] b)
    (hd : d=execWords [0x6e61da31] c)
    (he : e=execWords [0x4e71e431] d)
    (hf : f=execWords [0x4e70e430] e)
    (ht : t=execWords [0x4e911a07] f)
    (i : Nat) (hi : i<4) (ds : Nat → Fin 65536) (m : Fin 65536)
    (hmin : ∀ j<2, lane64 (s.readVReg128 1) j = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hv : ∀ j<4, lane32 (s.readVReg128 5) j = (BitVec.ofNat 16 (ds j).val).signExtend 32)
    (hl : 16 ≤ (BitVec.ofNat 16 (ds i).val).toInt)
    (hu : (BitVec.ofNat 16 (ds i).val).toInt ≤ 4096) :
    lane32 (t.readVReg128 7) i=if ds i=m then ~~~0#32 else 0#32 := by
  have A : a.readVReg128 1=s.readVReg128 1 ∧ a.readVReg128 5=s.readVReg128 5 ∧
      a.readVReg128 16=ushllRes false 32 0 (s.readVReg128 5) := by rw [ha]; exact ⟨rfl,rfl,rfl⟩
  have B : b.readVReg128 1=a.readVReg128 1 ∧ b.readVReg128 5=a.readVReg128 5 ∧
      b.readVReg128 16=(simdIntToFp true true true (a.readVReg128 16)).1 := by rw [hb]; exact ⟨rfl,rfl,rfl⟩
  have C : c.readVReg128 1=b.readVReg128 1 ∧ c.readVReg128 16=b.readVReg128 16 ∧
      c.readVReg128 17=ushllRes true 32 0 (b.readVReg128 5) := by rw [hc]; exact ⟨rfl,rfl,rfl⟩
  have D : d.readVReg128 1=c.readVReg128 1 ∧ d.readVReg128 16=c.readVReg128 16 ∧
      d.readVReg128 17=(simdIntToFp true true true (c.readVReg128 17)).1 := by rw [hd]; exact ⟨rfl,rfl,rfl⟩
  have E : e.readVReg128 1=d.readVReg128 1 ∧ e.readVReg128 16=d.readVReg128 16 ∧
      e.readVReg128 17=(simdFpCompareEq true true (d.readVReg128 1) (d.readVReg128 17)).1 := by rw [he]; exact ⟨rfl,rfl,rfl⟩
  have F : f.readVReg128 17=e.readVReg128 17 ∧
      f.readVReg128 16=(simdFpCompareEq true true (e.readVReg128 1) (e.readVReg128 16)).1 := by rw [hf]; exact ⟨rfl,rfl⟩
  have T : lane32 (t.readVReg128 7) i =
      if i<2 then (lane64 (f.readVReg128 16) i).truncate 32
      else (lane64 (f.readVReg128 17) (i-2)).truncate 32 := by rw [ht]; exact uzp1_mask_high_lane f i hi
  rw [T]
  by_cases h : i<2
  · rw [ite_eq_left h,F.2,E.1,D.1,C.1,B.1,A.1,E.2.1,D.2.1,C.2.1,B.2.2,A.2.2,fcmeq64_lane _ _ i h,
      ucvtf64_lane _ i h,ushll32_lane false _ i h,hmin i h]
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
    rw [hv i hi]
    have H := vector_minimum_mask (ds i) m hl hu
    change (if fpEq64 _ _ then ~~~0#64 else 0#64)=_ at H
    rw [H]
    split <;> rfl
  · rw [ite_eq_right h,F.1,E.2.2,D.1,C.1,B.1,A.1,D.2.2,C.2.2,B.2.1,A.2.1,
      fcmeq64_lane _ _ (i-2) (by omega),ucvtf64_lane _ (i-2) (by omega),ushll32_lane true _ (i-2) (by omega),hmin (i-2) (by omega)]
    simp only [ite_true]
    rw [show i-2+2=i by omega,hv i hi]
    have H := vector_minimum_mask (ds i) m hl hu
    change (if fpEq64 _ _ then ~~~0#64 else 0#64)=_ at H
    rw [H]
    split <;> rfl

theorem vector_min_pack_high (s : Arm64.State) (i : Nat) (hi : i<4)
    (ds : Nat → Fin 65536) (m : Fin 65536)
    (hmin : ∀ j<2, lane64 (s.readVReg128 1) j = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hv : ∀ j<4, lane32 (s.readVReg128 5) j = (BitVec.ofNat 16 (ds j).val).signExtend 32)
    (hl : 16 ≤ (BitVec.ofNat 16 (ds i).val).toInt)
    (hu : (BitVec.ofNat 16 (ds i).val).toInt ≤ 4096) :
    lane32 ((execWords [0x2f20a4b0,0x6e61da10,0x6f20a4b1,0x6e61da31,0x4e71e431,0x4e70e430,0x4e911a07] s).readVReg128 7) i =
      if ds i=m then ~~~0#32 else 0#32 := by
  let a := execWords [0x2f20a4b0] s
  let b := execWords [0x6e61da10] a
  let c := execWords [0x6f20a4b1] b
  let d := execWords [0x6e61da31] c
  let e := execWords [0x4e71e431] d
  let f := execWords [0x4e70e430] e
  let t := execWords [0x4e911a07] f
  have R := min_pack_high_cut s a b c d e f t rfl rfl rfl rfl rfl rfl rfl i hi ds m hmin hv hl hu
  simp only [exec_cons]
  exact R

#print axioms vector_min_pack_high

theorem vector_range_widen_high (s : Arm64.State) (i : Nat) (hi : i<4)
    (hc : lane16 (s.readVReg128 11) i = 0xfff0#16)
    (hr : lane16 (s.readVReg128 12) i = 4081#16) :
    lane32 ((execWords [0x0e6b8463,0x2e633583,0x0f10a463] s).readVReg128 3) i =
      if lane16 (s.readVReg128 3) i-16#16 < 4081#16 then ~~~0#32 else 0#32 := by
  let a := (((default : Arm64.State).writeVReg128 2 (s.readVReg128 3)).writeVReg128
    11 (s.readVReg128 11)).writeVReg128 12 (s.readVReg128 12)
  exact vector_range_widen a i hi hc hr

theorem vector_w_product_high (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x6e21d8a5,0x6e32dca5] s).readVReg128 5) i =
      fpMul32 (evalIntToFp32_32 true (lane32 (s.readVReg128 5) i)) (lane32 (s.readVReg128 18) i) := by
  let a := ((default : Arm64.State).writeVReg128 4 (s.readVReg128 5)).writeVReg128 18 (s.readVReg128 18)
  exact vector_w_product a i hi

theorem vector_w_final_select_high (s : Arm64.State) (i : Nat) (hi : i<4)
    (d m : Fin 65536)
    (hr : lane32 (s.readVReg128 3) i =
      if BitVec.ofNat 16 d.val - 16#16 < 4081#16 then ~~~0#32 else 0#32)
    (he : 16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      lane32 (s.readVReg128 7) i = if d=m then ~~~0#32 else 0#32)
    (hp : 16 ≤ (BitVec.ofNat 16 d.val).toInt → (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      lane32 (s.readVReg128 5) i = specializedDenominator32 (BitVec.ofNat 16 d.val))
    (hh : lane32 (s.readVReg128 19) i=0x41200000#32) :
    lane32 ((execWords [0x4e671c63,0x6e731ca3] s).readVReg128 3) i =
      fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  let a := ((((default : Arm64.State).writeVReg128 2 (s.readVReg128 3)).writeVReg128
    6 (s.readVReg128 7)).writeVReg128 4 (s.readVReg128 5)).writeVReg128 19 (s.readVReg128 19)
  exact vector_w_final_select a i hi d m hr he hp hh

#print axioms vector_range_widen_high
#print axioms vector_w_product_high
#print axioms vector_w_final_select_high

end StereoApprox.Canonical
