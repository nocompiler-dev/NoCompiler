import CanonicalVectorBody
import Std.Tactic.BVDecide
import NoCompiler.ISA.AArch64.Rel.SoundVecShift

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The measured USHLL widens the two column indices from the low 64 bits. -/
def wideIndices (v : BitVec 128) : BitVec 128 :=
  ((v.extractLsb' 32 32).zeroExtend 64) ++ ((v.truncate 32).zeroExtend 64)

private theorem ushll_bits (v : BitVec 128) :
    ((v.truncate 64 &&& 0xffffffff#64).zeroExtend 128 |||
      (((v.truncate 64 >>> 32) &&& 0xffffffff#64).zeroExtend 128 <<< 64)) = wideIndices v := by
  unfold wideIndices
  bv_decide

private theorem widen_indices (s : Arm64.State) : execWords [0x2f20a58d] s =
    (s.writeVReg128 13 (wideIndices (s.readVReg128 12))).advancePC := by
  change (s.writeVReg128 13 (ushllRes false 32 0 (s.readVReg128 12))).advancePC = _
  have h (v : BitVec 128) : ushllRes false 32 0 v = wideIndices v := by
    rw [ushllRes_eq]
    change (0#128 |||
      (BitVec.zeroExtend 128 ((v.truncate 64 >>> 0) &&& ((1#64 <<< 32)-1#64)) <<< 0 <<< 0) |||
      (BitVec.zeroExtend 128 ((v.truncate 64 >>> 32) &&& ((1#64 <<< 32)-1#64)) <<< 0 <<< 64)) = _
    simpa using ushll_bits v
  rw [h]

private theorem convert_indices (s : Arm64.State) : execWords [0x6e61d9ad] s =
    ((s.writeVReg128 13 (simdIntToFp true true true (s.readVReg128 13)).1).orFpsr
      (simdIntToFp true true true (s.readVReg128 13)).2).advancePC := rfl

private theorem load_disparities (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 8 = true) :
    execWords [0xfc40854e] s = ((s.writeReg64 (.gpr 10) (s.regs.read 10+8#64)).writeVReg64 14
      (s.mem.read64 (s.regs.read 10))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 10) 8) then s.setStatus (.Exception "permission fault") else
    ((s.writeReg64 (.gpr 10) (s.regs.read 10+8#64)).writeVReg64 14 (s.mem.read64 (s.regs.read 10))).advancePC) = _
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]

def vectorInputWords := standardVectorWords.take 3

/-- Actual vector iteration input: two widened integer columns, two loaded
binary32 disparities and an eight-byte post-increment. -/
theorem vector_input_effect (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 8 = true) :
    let t := execWords vectorInputWords s
    t.readVReg128 13 = (simdIntToFp true true true (wideIndices (s.readVReg128 12))).1 ∧
    t.readVReg128 14 = (s.mem.read64 (s.regs.read 10)).zeroExtend 128 ∧
    t.regs = s.regs.write 10 (s.regs.read 10+8#64) ∧ t.mem = s.mem ∧ t.status = s.status := by
  dsimp only
  rw [show vectorInputWords = [0x2f20a58d,0x6e61d9ad,0xfc40854e] by decide,
    exec_cons,widen_indices,exec_cons,convert_indices,load_disparities]
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact h

theorem vector_input_frame (s : Arm64.State) (h : s.mem.canRead (s.regs.read 10) 8 = true) :
    let t := execWords vectorInputWords s
    t.sp = s.sp ∧ t.pc = s.pc+12#64 ∧
    (∀ j : BitVec 5, j ≠ 13 → j ≠ 14 → t.readVReg128 j = s.readVReg128 j) := by
  dsimp only
  rw [show vectorInputWords = [0x2f20a58d,0x6e61d9ad,0xfc40854e] by decide,
    exec_cons,widen_indices,exec_cons,convert_indices,load_disparities]
  · refine ⟨rfl,?_,?_⟩
    · change s.pc+4#64+4#64+4#64 = _; bv_omega
    · intro j h13 h14
      simp only [State.advancePC,State.orFpsr,State.writeReg64,State.writeVReg64,State.writeVReg128,
        State.readVReg128,VRegFile.write,VRegFile.read,h13,h14,ite_false]
  · exact h

/-- The actual conversion preserves the correspondence between the two
32-bit index lanes and the binary64 index values. -/
theorem vector_index_lane (v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (simdIntToFp true true true (wideIndices v)).1 i = evalIntToFp64_32 true (lane32 v i) := by
  have h : lane64 (wideIndices v) i = (lane32 v i).zeroExtend 64 := by
    have hi' : i=0 ∨ i=1 := by omega
    rcases hi' with rfl|rfl <;> unfold wideIndices lane64 lane32 getSimdLane <;> bv_decide
  change lane64 (genSimdLanes true 64 (fun j => (evalIntToFp64_64 true (lane64 (wideIndices v) j)).zeroExtend 128)) i = _
  unfold lane64 at *
  rw [getSimdLane_trunc64 (by decide), laneN_gen (by decide), ite_eq_left (show i < (if true then 128 else 64)/64 from hi), ofNat_zext64,h]
  unfold evalIntToFp64_64 evalIntToFp64_32 evalFixedToFp64_64 evalFixedToFp64_32 fixedToFp
  -- Both unsigned inputs carry the same natural magnitude, including zero.
  by_cases hz : lane32 v i = 0
  · simp [hz] <;> rfl
  · have he : (lane32 v i).zeroExtend 64 ≠ 0 := by
      intro h0; have H := congrArg (fun z : BitVec 64 => z.truncate 32) h0
      simp at H; exact hz H
    rw [show ((lane32 v i).zeroExtend 64 == 0#64) = false by exact beq_eq_false_iff_ne.mpr he]
    rw [show (lane32 v i == 0#32) = false by exact beq_eq_false_iff_ne.mpr hz]
    simp only [Bool.false_eq_true,ite_false,Bool.not_true,Bool.false_and]
    have H : ((lane32 v i).zeroExtend 64).toNat = (lane32 v i).toNat := by
      rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (Nat.lt_trans (lane32 v i).isLt (by decide))]
    rw [H]
    rfl

end StereoApprox.Canonical
