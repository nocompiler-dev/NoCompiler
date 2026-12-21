import CanonicalCallerGuard
import CanonicalFastRun

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def callerWSelectWords := (callerScalarGuardWords.drop 7).take 2

private theorem compare_select (s : Arm64.State) :
    execWords callerWSelectWords s =
      let c := if s.pstate.z then true else
        (AddWithCarry32 ((s.regs.read 10).truncate 32) (~~~((s.regs.read 20).truncate 32)) true).2.c
      let a := execWords [0x7a541142] s
      (a.writeVReg32 1 (if !c then s.readVReg32 1 else s.readVReg32 10)).advancePC := by
  have A : execWords [0x7a541142] s =
      if !s.pstate.z then
        (s.setPState (AddWithCarry32 ((s.regs.read 10).truncate 32)
          (~~~((s.regs.read 20).truncate 32)) true).2).advancePC
      else (s.setPState (PState.ofBits4 2)).advancePC := by
    change execCondCompare .W32 true false (.gpr 10) _ (.gpr 20) 2 .NE s = _
    unfold execCondCompare evalAddSub
    simp [ConditionHolds,State.readReg,State.readReg32,State.readReg64]
  rw [show callerWSelectWords = [0x7a541142,0x1e2a3c21] by decide,exec_cons,A]
  dsimp only
  cases s.pstate.z <;> simp only [Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true] <;> rfl

private theorem cmp_carry (a : BitVec 32) :
    (AddWithCarry32 a (~~~4081#32) true).2.c = decide (4081#32 ≤ a) := by
  change (1#33 + ((~~~4081#32).zeroExtend 33 + a.zeroExtend 33)).msb = _
  bv_decide

theorem caller_w_select (s : Arm64.State) (d m : Fin 65536)
    (hr : (s.regs.read 10).truncate 32 =
      (((BitVec.ofNat 16 d.val).signExtend 32 - 16#32).truncate 16).zeroExtend 32)
    (hc : (s.regs.read 20).truncate 32 = 4081#32)
    (hz : 16 ≤ (BitVec.ofNat 16 d.val).toInt →
      (BitVec.ofNat 16 d.val).toInt ≤ 4096 → s.pstate.z = decide (d=m))
    (hw : 16 ≤ (BitVec.ofNat 16 d.val).toInt →
      (BitVec.ofNat 16 d.val).toInt ≤ 4096 →
      s.readVReg32 1 = specializedDenominator32 (BitVec.ofNat 16 d.val))
    (hh : s.readVReg32 10 = 0x41200000) :
    (execWords callerWSelectWords s).readVReg32 1 =
      fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  rw [compare_select]
  change (((if !(if s.pstate.z then true else
        (AddWithCarry32 ((s.regs.read 10).truncate 32) (~~~((s.regs.read 20).truncate 32)) true).2.c)
        then s.readVReg32 1 else s.readVReg32 10).zeroExtend 128).truncate 32) = _
  rw [hr,hc,cmp_carry]
  have Z (v : BitVec 32) : (v.zeroExtend 128).truncate 32 = v := by simp
  rw [Z]
  unfold fastPreW admittedDisparity
  have R := caller_w_range d
  have T (a : BitVec 16) : decide (4081#32 ≤ a.zeroExtend 32) = !decide (a < 4081#16) := by bv_decide
  rw [T,R]
  by_cases h : 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096
  · rw [hz h.1 h.2,hw h.1 h.2,hh]
    have E : BitVec.ofNat 16 d.val = BitVec.ofNat 16 m.val ↔ d=m := by
      constructor
      · intro e
        apply Fin.ext
        simpa [Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt m.isLt] using congrArg BitVec.toNat e
      · intro e
        rw [e]
    by_cases he : d=m
    · subst m
      rw [ite_eq_right (show ¬ admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 d.val) from fun e => e.2.2 rfl)]
      simp
    · have H : BitVec.ofNat 16 d.val ≠ BitVec.ofNat 16 m.val := fun e => he (E.mp e)
      rw [ite_eq_left (show admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) from ⟨h.1,h.2,H⟩)]
      rw [decide_eq_false he,decide_eq_true h]
      rfl
  · rw [hh,ite_eq_right (show ¬ admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) from fun e => h ⟨e.1,e.2.1⟩)]
    rw [decide_eq_false h]
    cases s.pstate.z <;> rfl

end StereoApprox.Canonical
