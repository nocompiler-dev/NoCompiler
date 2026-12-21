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

end StereoApprox.Canonical
