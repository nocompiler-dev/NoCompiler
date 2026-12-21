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

def xVectorOut (s : Arm64.State) := s.regs.read 9-16#64

theorem x_vector_store (s : Arm64.State)
    (h0 : s.mem.canWrite (xVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 9) 16=true) :
    execWords [0xad3f9925] s =
      (s.setMem ((s.mem.write128 (xVectorOut s) (s.readVReg128 5)).write128
        (s.regs.read 9) (s.readVReg128 6))).advancePC := by
  have H0 : s.mem.canWrite (s.regs.read 9+(-16#64)) 16=true := by
    rw [show ∀ a : BitVec 64, a+(-16#64)=a-16#64 by intro a; bv_omega]; exact h0
  have H1 : s.mem.canWrite (s.regs.read 9+(-16#64)+16#64) 16=true := by
    rw [show ∀ a : BitVec 64, a+(-16#64)+16#64=a by intro a; bv_omega]; exact h1
  change (if !(s.mem.canWrite (s.regs.read 9+(-16#64)) 16 &&
        s.mem.canWrite (s.regs.read 9+(-16#64)+16#64) 16) then _ else _) = _
  simp only [H0,H1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change (s.setMem ((s.mem.write128 (s.regs.read 9+(-16#64)) (s.readVReg128 5)).write128
    (s.regs.read 9+(-16#64)+16#64) (s.readVReg128 6))).advancePC = _
  rw [show ∀ a : BitVec 64, a+(-16#64)+16#64=a by intro a; bv_omega,
    show ∀ a : BitVec 64, a+(-16#64)=a-16#64 by intro a; bv_omega]
  rfl

#print axioms x_vector_store

private theorem readLE_writeLE_in16 (M : NoCompiler.Rel.Mem) (b : Word) (V : Nat) {k : Nat} (hk : k+4 ≤ 16) :
    readLE (writeLE M b V 16) (b + BitVec.ofNat 64 k) 4 = (V / 256^k) % 256^4 := by
  apply NoCompiler.Rel.readLE_of_bytes
  intro i hi
  rw [Machine.Bytes.writeLE_apply _ _ _ (by decide)]
  have e : (b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - b).toNat = k+i := by
    have h : b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - b = BitVec.ofNat 64 (k+i) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [h]; simp; omega
  rw [e, ite_eq_left (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem x_vector_store_lanes (s : Arm64.State)
    (h0 : s.mem.canWrite (xVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 9) 16=true)
    (i : Nat) (hi : i<4) :
    let t := execWords [0xad3f9925] s
    t.mem.read32 (xVectorOut s+BitVec.ofNat 64 (4*i))=lane32 (s.readVReg128 5) i ∧
    t.mem.read32 (s.regs.read 9+BitVec.ofNat 64 (4*i))=lane32 (s.readVReg128 6) i := by
  rw [x_vector_store s h0 h1]
  dsimp only
  change ( (s.mem.write128 (xVectorOut s) (s.readVReg128 5)).write128
    (s.regs.read 9) (s.readVReg128 6)).read32 _ = _ ∧
    ( (s.mem.write128 (xVectorOut s) (s.readVReg128 5)).write128
    (s.regs.read 9) (s.readVReg128 6)).read32 _ = _
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [← readLE_view4,view_write128,view_write128]
  · rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [readLE_writeLE_in16 _ _ _ (by omega : 4*i+4≤16),lane32_toNat]
    · intro j hj
      unfold xVectorOut
      have E : s.regs.read 9-16#64+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j-s.regs.read 9 =
          BitVec.ofNat 64 (4*i+j)-16#64 := by rw [BitVec.ofNat_add]; bv_omega
      rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
      have B : 4*i+j<16 := by omega
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4*i+j<2^64 by omega)]
      omega
  · rw [readLE_writeLE_in16 _ _ _ (by omega : 4*i+4≤16),lane32_toNat]

#print axioms x_vector_store_lanes

theorem x_vector_store_other (s : Arm64.State)
    (h0 : s.mem.canWrite (xVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 9) 16=true)
    (p : BitVec 64) (hp : 32≤(p-xVectorOut s).toNat) :
    (execWords [0xad3f9925] s).mem.read8 p=s.mem.read8 p := by
  rw [x_vector_store s h0 h1]
  change view (((s.mem.write128 (xVectorOut s) (s.readVReg128 5)).write128
    (s.regs.read 9) (s.readVReg128 6))) p=view s.mem p
  rw [view_write128,view_write128,NoCompiler.writeLE_other,NoCompiler.writeLE_other]
  · omega
  · have E : p-s.regs.read 9=(p-xVectorOut s)-16#64 := by unfold xVectorOut; bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have H := (p-xVectorOut s).isLt
    omega

#print axioms x_vector_store_other

end StereoApprox.Canonical
