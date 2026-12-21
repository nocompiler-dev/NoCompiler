import CanonicalCallerGuard

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def fallbackMinWords := (callerFallbackControlWords.drop 8).take 3

private theorem convert_unsigned (s : Arm64.State) : execWords [0x1e630182] s =
    ((s.writeVReg64 2 (evalIntToFp64_32 true ((s.regs.read 12).truncate 32))).orFpsr
      (evalIntToFpFlags64_32 true ((s.regs.read 12).truncate 32))).advancePC := rfl

private theorem compare_min (s : Arm64.State) : execWords [0x1e622000] s =
    ((s.setPState (evalFpCmp64 false (s.readVReg64 0) (s.readVReg64 2))).orFpsr
      (evalFpCmpFlags64 false (s.readVReg64 0) (s.readVReg64 2))).advancePC := rfl

private theorem jump_skip (s : Arm64.State) : execWords [0x54fffec1] s =
    if !s.pstate.z then s.setPC (s.pc+(-40#64)) else s.advancePC := rfl

private theorem jump_reject (s : Arm64.State) : execWords [0x17ffffe2] s =
    s.setPC (s.pc+(-120#64)) := rfl

def callerMinBranch (s : Arm64.State) : Arm64.State :=
  let t := execWords fallbackMinWords s
  if t.pc=0x1028f5c then execWords [0x17ffffe2] t else t

theorem caller_min_branch (s : Arm64.State) (d m : Fin 65536) (hp : s.pc=0x1028f50)
    (hd : (s.regs.read 12).truncate 32 = (BitVec.ofNat 16 d.val).signExtend 32)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hl : 16 ≤ (BitVec.ofNat 16 d.val).toInt) (hu : (BitVec.ofNat 16 d.val).toInt ≤ 4096) :
    let t := callerMinBranch s
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧
    t.pc=if d=m then 0x1028ee4 else 0x1028f30 := by
  let a := ((s.writeVReg64 2 (evalIntToFp64_32 true ((s.regs.read 12).truncate 32))).orFpsr
      (evalIntToFpFlags64_32 true ((s.regs.read 12).truncate 32))).advancePC
  let b := ((a.setPState (evalFpCmp64 false (a.readVReg64 0) (a.readVReg64 2))).orFpsr
      (evalFpCmpFlags64 false (a.readVReg64 0) (a.readVReg64 2))).advancePC
  have ha : a.readVReg64 2 = signedDisparity64 (BitVec.ofNat 16 d.val) := by
    change ((evalIntToFp64_32 true ((s.regs.read 12).truncate 32)).zeroExtend 128).truncate 64 = _
    rw [hd,(caller_unsigned_conversions d hl hu).1]
    simp
  have hb : b.pstate.z = decide (d=m) := by
    change (evalFpCmp64 false (s.readVReg64 0) (a.readVReg64 2)).z = _
    rw [hm,ha]
    rw [show (evalFpCmp64 false (signedDisparity64 (BitVec.ofNat 16 m.val))
      (signedDisparity64 (BitVec.ofNat 16 d.val))).z =
      fpEq64 (signedDisparity64 (BitVec.ofNat 16 m.val)) (signedDisparity64 (BitVec.ofNat 16 d.val)) by
        unfold evalFpCmp64 fpCmp
        have H1 := fpIsNaN_false _ _ (signed_disparity_value d)
        have H2 := fpIsNaN_false _ _ (signed_disparity_value m)
        rw [H1,H2]
        simp only [Bool.false_or,Bool.false_eq_true,ite_false]
        unfold fpEq64
        split <;> simp_all <;> split <;> rfl]
    exact caller_minimum_compare d m
  have E : execWords fallbackMinWords s = if !b.pstate.z then b.setPC (b.pc+(-40#64)) else b.advancePC := by
    rw [show fallbackMinWords = [0x1e630182,0x1e622000,0x54fffec1] by decide,
      exec_cons,convert_unsigned,exec_cons,compare_min,jump_skip]
  dsimp only [callerMinBranch]
  rw [E,hb]
  by_cases h : d=m
  · simp only [h,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    have P : b.advancePC.pc=0x1028f5c := by
      change s.pc+4#64+4#64+4#64 = _
      rw [hp]
      decide
    rw [P,ite_eq_left rfl,jump_reject]
    exact ⟨rfl,rfl,rfl,by change b.advancePC.pc+(-120#64) = _; rw [P]; decide⟩
  · simp only [h,decide_false,Bool.not_false,ite_true,ite_false]
    have P : (b.setPC (b.pc+(-40#64))).pc=0x1028f30 := by
      change s.pc+4#64+4#64+(-40#64) = _
      rw [hp]
      decide
    rw [P,ite_eq_right (by decide)]
    exact ⟨rfl,rfl,rfl,P⟩

theorem caller_min_frame (s : Arm64.State) :
    let t := callerMinBranch s
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠2 → t.readVReg64 r=s.readVReg64 r) := by
  unfold callerMinBranch
  dsimp only
  rw [show fallbackMinWords = [0x1e630182,0x1e622000,0x54fffec1] by decide,
    exec_cons,convert_unsigned,exec_cons,compare_min,jump_skip]
  split <;> split <;> try rw [jump_reject]
  all_goals
    refine ⟨rfl,rfl,rfl,?_⟩
    intro r hr
    change (if r=2 then _ else s.readVReg128 r).truncate 64 = _
    rw [ite_eq_right hr]
    rfl

end StereoApprox.Canonical
