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

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def callerWPrefixWords := (callerScalarGuardWords.drop 1).take 6

private theorem sub16 (a : BitVec 32) :
    (AddWithCarry32 a (~~~16#32) true).1 = a-16 := by
  change ((1#33 + ((~~~16#32).zeroExtend 33 + a.zeroExtend 33)).truncate 32) = _
  bv_decide

private theorem prefix_sub (s : Arm64.State) : execWords [0x5100414d] s =
    (s.writeReg32 (.gpr 13) ((s.regs.read 10).truncate 32-16#32)).advancePC := by
  change execAddSubImm .W32 .SUB (.gpr 13) (.gpr 10) 16 false s = _
  unfold execAddSubImm evalAddSub
  simp only [State.readReg,State.readReg32,State.readReg64]
  change (s.writeReg .W32 (.gpr 13) ((AddWithCarry32
    (((s.regs.read 10).truncate 32).zeroExtend 64 |>.truncate 32) (~~~16#32) true).1.zeroExtend 64)).advancePC = _
  have T (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by simp
  unfold State.writeReg State.writeReg32
  rw [T,sub16,T]
  rfl

/-- Register inputs to the measured CCMP/FCSEL cut, derived from the six
preceding arithmetic instructions after the signed short load. -/
theorem caller_w_prefix (s : Arm64.State) (d m : Fin 65536)
    (hd : (s.regs.read 10).truncate 32 = (BitVec.ofNat 16 d.val).signExtend 32)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hc : s.readVReg32 9 = 0x3f200000) :
    let t := execWords callerWPrefixWords s
    (t.regs.read 10).truncate 32 =
      (((BitVec.ofNat 16 d.val).signExtend 32 - 16#32).truncate 16).zeroExtend 32 ∧
    (t.regs.read 20).truncate 32 = (s.regs.read 20).truncate 32 ∧
    t.readVReg32 10 = s.readVReg32 10 ∧
    (∀ _hl : 16 ≤ (BitVec.ofNat 16 d.val).toInt,
      ∀ _hu : (BitVec.ofNat 16 d.val).toInt ≤ 4096,
      t.pstate.z = decide (d=m) ∧ t.readVReg32 1 = specializedDenominator32 (BitVec.ofNat 16 d.val)) := by
  dsimp only
  rw [show callerWPrefixWords = [0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa] by decide,exec_cons,prefix_sub]
  constructor
  · have M (q : Arm64.State) : execWords [0x12003daa] q =
        (q.writeReg32 (.gpr 10) (((q.regs.read 13).truncate 32) &&& 0xffff#32)).advancePC := by
      change execLogicalImm .W32 .AND (.gpr 10) (.gpr 13) 0x0000ffff0000ffff#64 q = _
      unfold execLogicalImm evalLogical
      simp [State.readReg,State.readReg32,State.readReg64,State.writeReg,State.writeReg32]
    rw [exec_cons,exec_cons,exec_cons,exec_cons,M]
    change (((((s.regs.read 10).truncate 32-16#32).zeroExtend 64).truncate 32 &&& 0xffff#32).zeroExtend 64).truncate 32 = _
    rw [hd]
    have H (a : BitVec 32) : (((a.zeroExtend 64).truncate 32 &&& 0xffff#32).zeroExtend 64).truncate 32 = (a.truncate 16).zeroExtend 32 := by bv_decide
    exact H _
  refine ⟨rfl,rfl,?_⟩
  intro hl hu
  have H := caller_unsigned_conversions d hl hu
  constructor
  · change (evalFpCmp64 false (s.readVReg64 0)
      ((evalIntToFp64_32 true ((s.regs.read 10).truncate 32)).zeroExtend 128 |>.truncate 64)).z = _
    rw [hm,hd,H.1]
    simp only [show ∀ a : BitVec 64, (a.zeroExtend 128).truncate 64 = a by intro a; simp]
    exact caller_minimum_flag d m
  · change ((fpMul32 ((evalIntToFp32_32 true ((s.regs.read 10).truncate 32)).zeroExtend 128 |>.truncate 32)
      (s.readVReg32 9)).zeroExtend 128 |>.truncate 32) = _
    rw [hc,hd]
    simpa using H.2

/-- All eight scalar arithmetic instructions produce the caller's guarded W. -/
theorem caller_w_arithmetic (s : Arm64.State) (d m : Fin 65536)
    (hd : (s.regs.read 10).truncate 32 = (BitVec.ofNat 16 d.val).signExtend 32)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hc : s.readVReg32 9 = 0x3f200000)
    (hr : (s.regs.read 20).truncate 32 = 4081#32)
    (hh : s.readVReg32 10 = 0x41200000) :
    (execWords ((callerScalarGuardWords.drop 1).take 8) s).readVReg32 1 =
      fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  have P := caller_w_prefix s d m hd hm hc
  rw [show (callerScalarGuardWords.drop 1).take 8 = callerWPrefixWords ++ callerWSelectWords by decide]
  change (execWords callerWSelectWords (execWords callerWPrefixWords s)).readVReg32 1 = _
  exact caller_w_select _ d m P.1 (P.2.1.trans hr)
    (fun l u => (P.2.2.2 l u).1) (fun l u => (P.2.2.2 l u).2) (P.2.2.1.trans hh)

#print axioms caller_w_arithmetic

private theorem caller_w_load (s : Arm64.State)
    (hp : s.mem.canRead (s.regs.read 11) 2=true) :
    execWords [0x78c0256a] s =
      ((s.writeReg64 (.gpr 11) (s.regs.read 11+2#64)).writeReg32
        (.gpr 10) ((s.mem.readSized .H16 true (s.regs.read 11)).truncate 32)).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 11) 2) then s.setStatus (.Exception "permission fault") else _) = _
  simp only [hp,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

/-- The signed short load and eight arithmetic instructions establish W
directly from the source memory at the scalar loop head. -/
theorem caller_w_loaded (s : Arm64.State) (d m : Fin 65536)
    (hp : s.mem.canRead (s.regs.read 11) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 11) = (BitVec.ofNat 16 d.val).signExtend 64)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hc : s.readVReg32 9 = 0x3f200000)
    (hr : (s.regs.read 20).truncate 32 = 4081#32)
    (hh : s.readVReg32 10 = 0x41200000) :
    (execWords (callerScalarGuardWords.take 9) s).readVReg32 1 =
      fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  rw [show callerScalarGuardWords.take 9 =
      [0x78c0256a,0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21] by decide,
    exec_cons,caller_w_load s hp]
  let a := ((s.writeReg64 (.gpr 11) (s.regs.read 11+2#64)).writeReg32
    (.gpr 10) ((s.mem.readSized .H16 true (s.regs.read 11)).truncate 32)).advancePC
  have A : (a.regs.read 10).truncate 32 = (BitVec.ofNat 16 d.val).signExtend 32 := by
    change (((s.mem.readSized .H16 true (s.regs.read 11)).truncate 32).zeroExtend 64).truncate 32 = _
    rw [hd]
    have H (v : BitVec 16) : (((v.signExtend 64).truncate 32).zeroExtend 64).truncate 32 = v.signExtend 32 := by bv_decide
    exact H _
  exact caller_w_arithmetic a d m A hm hc hr hh

#print axioms caller_w_loaded

end StereoApprox.Canonical
