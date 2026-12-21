import CanonicalTransition

namespace StereoApprox.Canonical
open Arm64 NoCompiler StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Decoded D-register pair load from the measured stack frame. -/
theorem reference_pair_load (s : Arm64.State) (w : BitVec 32) (r q : BitVec 5) (off : BitVec 64)
    (hd : Arm64.decode w=some (.ldpSimd .D64 r q (.Offset .sp off)))
    (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+off) 8=true)
    (hq : s.mem.canRead (s.sp+off+8#64) 8=true) :
    execWords [w] s =
      ((s.writeVReg64 r (s.mem.read64 (s.sp+off))).writeVReg64 q
        (s.mem.read64 (s.sp+off+8#64))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+off) 8 && s.mem.canRead (s.sp+off+8#64) 8) then
      s.setStatus (.Exception "permission fault") else
    ((s.writeVReg64 r (s.mem.read64 (s.sp+off))).writeVReg64 q
      (s.mem.read64 (s.sp+off+8#64))).advancePC) = _
  simp only [ha,hr,hq,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_self]

/-- The actual first canonical Q pair is loaded from SP+224, with no
memory or GPR changes. -/
theorem reference_q_first_pair (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+224#64) 8=true)
    (hq : s.mem.canRead (s.sp+232#64) 8=true) :
    let t := execWords [0x6d4e0be1] s
    t.readVReg64 1=s.mem.read64 (s.sp+224#64) ∧
    t.readVReg64 2=s.mem.read64 (s.sp+232#64) ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.pc=s.pc+4#64 := by
  have E := reference_pair_load s 0x6d4e0be1 1 2 224 (by decide) ha hr
    (by change s.mem.canRead (s.sp+224#64+8#64) 8=true; rw [BitVec.add_assoc]; exact hq)
  dsimp only
  rw [E]
  simp only [BitVec.add_assoc,State.writeVReg64,State.writeVReg128,State.readVReg64,
    State.readVReg128,State.advancePC,VRegFile.write,VRegFile.read]
  simp (config := {decide := true})

end StereoApprox.Canonical
