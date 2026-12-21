import CanonicalVectorRun

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000


/-- Decoded DUP of the low FP64 lane into both vector lanes. -/
theorem reference_dup64 (s : Arm64.State) (w : BitVec 32) (src dst : BitVec 5)
    (hd : Arm64.decode w=some (.simdInsDup true false 8 0 src dst)) :
    execWords [w] s=(s.writeVReg128 dst (broadcast64 (s.readVReg64 src))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (s.writeVReg128 dst (mapSimdLanes true 64 0#128
    (fun _ => getSimdLane (s.readVReg128 src) 64 0))).advancePC=_
  have E (v : BitVec 128) : getSimdLane v 64 0 =
      (v.truncate 64).zeroExtend 128 &&& ((1#128 <<< 64)-1#128) := by
    unfold getSimdLane
    bv_decide
  unfold broadcast64 State.readVReg64
  rw [E]

/-- Actual pair of canonical Q broadcasts before their stack store. -/
theorem reference_vector_broadcast_pair (s : Arm64.State) :
    let t := execWords (standardVectorEntryWords.take 2) s
    t.readVReg128 26=broadcast64 (s.readVReg64 24) ∧
    t.readVReg128 27=broadcast64 (s.readVReg64 20) ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.pc=s.pc+8#64 := by
  dsimp only
  rw [show standardVectorEntryWords.take 2=[0x4e08069b,0x4e08071a] by decide,
    exec_cons,reference_dup64 s _ 20 27 (by decide),reference_dup64 _ _ 24 26 (by decide)]
  simp [broadcast64,State.writeVReg128,State.readVReg128,State.readVReg64,
    State.advancePC,VRegFile.write,VRegFile.read,BitVec.add_assoc]

/-- Measured pair of 128-bit stack stores for Q[3,3] and Q[2,3]. -/
theorem reference_vector_store_pair (s : Arm64.State)
    (ha : s.spAligned=true) (h0 : s.mem.canWrite (s.sp+160#64) 16=true)
    (h1 : s.mem.canWrite (s.sp+176#64) 16=true) :
    execWords [0xad056ffa] s =
      (s.setMem ((s.mem.write128 (s.sp+160#64) (s.readVReg128 26)).write128
        (s.sp+176#64) (s.readVReg128 27))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canWrite (s.sp+160#64) 16 && s.mem.canWrite (s.sp+160#64+16#64) 16) then
      s.setStatus (.Exception "permission fault") else
      (s.setMem ((s.mem.write128 (s.sp+160#64) (s.readVReg128 26)).write128
        (s.sp+160#64+16#64) (s.readVReg128 27))).advancePC)=_
  rw [BitVec.add_assoc]
  simp only [ha,h0,show 160#64+16#64=176#64 by decide,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]

end StereoApprox.Canonical
