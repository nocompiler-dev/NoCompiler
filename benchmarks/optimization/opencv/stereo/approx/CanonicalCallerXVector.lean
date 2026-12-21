import CanonicalCallerX
import CanonicalCallerWLanes
import CanonicalCallerWVectorMem

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem x_vector_ucvtf (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x6e21d845] s).readVReg128 5) i =
      evalIntToFp32_32 true (lane32 (s.readVReg128 2) i) := by
  change lane32 (simdIntToFp true true false (s.readVReg128 2)).1 i=_
  exact ucvtf32_lane _ i hi

theorem x_vector_add_lane (a b : BitVec 128) (i : Nat) (hi : i<4) :
    lane32 (zipSimdLanes true 32 a b (fun x y => x+y)) i =
      lane32 a i+lane32 b i := by
  have J : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases J with rfl|rfl|rfl|rfl <;>
    unfold lane32 <;> rw [zip_eq_pack] <;>
    unfold pack packStep <;>
    rw [show List.range' 0 ((if true then 128 else 64)/32) = [0,1,2,3] by decide] <;>
    simp only [List.foldl_cons,List.foldl_nil,getSimdLane,lmask] <;>
    bv_decide

theorem x_vector_add (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4ea38446] s).readVReg128 6) i =
      lane32 (s.readVReg128 2) i + lane32 (s.readVReg128 3) i := by
  exact x_vector_add_lane _ _ i hi

theorem x_vector_sub (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4ea1d4a5] s).readVReg128 5) i =
      fpSub32 (lane32 (s.readVReg128 5) i) (lane32 (s.readVReg128 1) i) := by
  change lane32 (genSimdLanes true 32 (fun j => (fpSub32 (lane32 (s.readVReg128 5) j)
    (lane32 (s.readVReg128 1) j)).zeroExtend 128)) i=_
  unfold lane32
  rw [getSimdLane_trunc32,laneN_gen (by decide),ite_eq_left (show i < (if true then 128 else 64)/32 from hi),ofNat_zext32]
  simp

#print axioms x_vector_ucvtf
#print axioms x_vector_add
#print axioms x_vector_sub

theorem x_vector_ucvtf_high (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x6e21d8c6] s).readVReg128 6) i =
      evalIntToFp32_32 true (lane32 (s.readVReg128 6) i) := by
  exact ucvtf32_lane _ i hi

theorem x_vector_sub_high (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4ea1d4c6] s).readVReg128 6) i =
      fpSub32 (lane32 (s.readVReg128 6) i) (lane32 (s.readVReg128 1) i) := by
  change lane32 (genSimdLanes true 32 (fun j => (fpSub32 (lane32 (s.readVReg128 6) j)
    (lane32 (s.readVReg128 1) j)).zeroExtend 128)) i=_
  unfold lane32
  rw [getSimdLane_trunc32,laneN_gen (by decide),ite_eq_left (show i < (if true then 128 else 64)/32 from hi),ofNat_zext32]
  simp

private theorem x_low_frame (s : Arm64.State) :
    let t := execWords [0x6e21d845] s
    t.readVReg128 2=s.readVReg128 2 ∧ t.readVReg128 3=s.readVReg128 3 ∧
    t.readVReg128 1=s.readVReg128 1 := ⟨rfl,rfl,rfl⟩

private theorem x_add_frame (s : Arm64.State) :
    let t := execWords [0x4ea38446] s
    t.readVReg128 5=s.readVReg128 5 ∧ t.readVReg128 1=s.readVReg128 1 := ⟨rfl,rfl⟩

private theorem x_high_frame (s : Arm64.State) :
    let t := execWords [0x6e21d8c6] s
    t.readVReg128 5=s.readVReg128 5 ∧ t.readVReg128 1=s.readVReg128 1 := ⟨rfl,rfl⟩

private theorem x_sub_frame (s : Arm64.State) :
    let t := execWords [0x4ea1d4a5] s
    t.readVReg128 6=s.readVReg128 6 ∧ t.readVReg128 1=s.readVReg128 1 := ⟨rfl,rfl⟩

private theorem x_sub_high_frame (s : Arm64.State) :
    (execWords [0x4ea1d4c6] s).readVReg128 5=s.readVReg128 5 := rfl

private theorem x_vector_arithmetic_cut (s a b c d e : Arm64.State)
    (ha : a=execWords [0x6e21d845] s)
    (hb : b=execWords [0x4ea38446] a)
    (hc : c=execWords [0x6e21d8c6] b)
    (hd : d=execWords [0x4ea1d4a5] c)
    (he : e=execWords [0x4ea1d4c6] d)
    (width start : Nat)
    (indices : ∀ i<4, lane32 (s.readVReg128 2) i=BitVec.ofNat 32 (start+i))
    (four : ∀ i<4, lane32 (s.readVReg128 3) i=4#32)
    (center : ∀ i<4, lane32 (s.readVReg128 1) i=center32 width)
    (i : Nat) (hi : i<4) :
    lane32 (e.readVReg128 5) i=axis32 width (start+i) ∧
    lane32 (e.readVReg128 6) i=axis32 width (start+i+4) := by
  have A : lane32 (a.readVReg128 5) i = evalIntToFp32_32 true (lane32 (s.readVReg128 2) i) := by rw [ha]; exact x_vector_ucvtf s i hi
  have B : lane32 (b.readVReg128 6) i = lane32 (a.readVReg128 2) i + lane32 (a.readVReg128 3) i := by rw [hb]; exact x_vector_add a i hi
  have C : lane32 (c.readVReg128 6) i = evalIntToFp32_32 true (lane32 (b.readVReg128 6) i) := by rw [hc]; exact x_vector_ucvtf_high b i hi
  have D : lane32 (d.readVReg128 5) i = fpSub32 (lane32 (c.readVReg128 5) i) (lane32 (c.readVReg128 1) i) := by rw [hd]; exact x_vector_sub c i hi
  have E : lane32 (e.readVReg128 6) i = fpSub32 (lane32 (d.readVReg128 6) i) (lane32 (d.readVReg128 1) i) := by rw [he]; exact x_vector_sub_high d i hi
  have Fa : a.readVReg128 2=s.readVReg128 2 ∧ a.readVReg128 3=s.readVReg128 3 ∧
      a.readVReg128 1=s.readVReg128 1 := by rw [ha]; exact x_low_frame s
  have Fb : b.readVReg128 5=a.readVReg128 5 ∧ b.readVReg128 1=a.readVReg128 1 := by
    rw [hb]; exact x_add_frame a
  have Fc : c.readVReg128 5=b.readVReg128 5 ∧ c.readVReg128 1=b.readVReg128 1 := by
    rw [hc]; exact x_high_frame b
  have Fd : d.readVReg128 6=c.readVReg128 6 ∧ d.readVReg128 1=c.readVReg128 1 := by
    rw [hd]; exact x_sub_frame c
  have Fe : e.readVReg128 5=d.readVReg128 5 := by rw [he]; exact x_sub_high_frame d
  constructor
  · rw [Fe,D,Fc.1,Fb.1,A,Fc.2,Fb.2,Fa.2.2,indices i hi,center i hi]
    rfl
  · rw [E,Fd.1,C,B,Fa.1,Fa.2.1,Fd.2,Fc.2,Fb.2,Fa.2.2,indices i hi,four i hi,center i hi]
    unfold axis32
    rw [show (4#32)=BitVec.ofNat 32 4 by rfl,← BitVec.ofNat_add]

theorem x_vector_arithmetic (s : Arm64.State) (width start : Nat)
    (indices : ∀ i<4, lane32 (s.readVReg128 2) i=BitVec.ofNat 32 (start+i))
    (four : ∀ i<4, lane32 (s.readVReg128 3) i=4#32)
    (center : ∀ i<4, lane32 (s.readVReg128 1) i=center32 width)
    (i : Nat) (hi : i<4) :
    let t := execWords (callerXVectorWords.take 5) s
    lane32 (t.readVReg128 5) i=axis32 width (start+i) ∧
    lane32 (t.readVReg128 6) i=axis32 width (start+i+4) := by
  let a := execWords [0x6e21d845] s
  let b := execWords [0x4ea38446] a
  let c := execWords [0x6e21d8c6] b
  let d := execWords [0x4ea1d4a5] c
  let e := execWords [0x4ea1d4c6] d
  have R := x_vector_arithmetic_cut s a b c d e rfl rfl rfl rfl rfl width start indices four center i hi
  dsimp only
  rw [show callerXVectorWords.take 5=[0x6e21d845,0x4ea38446,0x6e21d8c6,0x4ea1d4a5,0x4ea1d4c6] by decide]
  simp only [exec_cons]
  exact R

#print axioms x_vector_arithmetic

end StereoApprox.Canonical
