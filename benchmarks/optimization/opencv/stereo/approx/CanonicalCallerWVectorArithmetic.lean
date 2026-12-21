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

end StereoApprox.Canonical
