import CanonicalCallerGuard
import CanonicalFastRun

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def callerWSelectWords := (callerScalarGuardWords.drop 7).take 2

private theorem compare_effect (s : Arm64.State) : execWords [0x7a541142] s =
      if !s.pstate.z then
        (s.setPState (AddWithCarry32 ((s.regs.read 10).truncate 32)
          (~~~((s.regs.read 20).truncate 32)) true).2).advancePC
      else (s.setPState (PState.ofBits4 2)).advancePC := by
  change execCondCompare .W32 true false (.gpr 10) _ (.gpr 20) 2 .NE s = _
  unfold execCondCompare evalAddSub
  simp [ConditionHolds,State.readReg,State.readReg32,State.readReg64]

private theorem compare_select (s : Arm64.State) :
    execWords callerWSelectWords s =
      let c := if s.pstate.z then true else
        (AddWithCarry32 ((s.regs.read 10).truncate 32) (~~~((s.regs.read 20).truncate 32)) true).2.c
      let a := execWords [0x7a541142] s
      (a.writeVReg32 1 (if !c then s.readVReg32 1 else s.readVReg32 10)).advancePC := by
  rw [show callerWSelectWords = [0x7a541142,0x1e2a3c21] by decide,exec_cons,compare_effect]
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

theorem caller_w_store (s : Arm64.State) (hp : s.mem.canWrite (s.regs.read 12) 4=true) :
    execWords [0xbc004581] s =
      ((s.setMem (s.mem.write32 (s.regs.read 12) (s.readVReg32 1))).writeReg64
        (.gpr 12) (s.regs.read 12+4#64)).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 12) 4) then s.setStatus (.Exception "permission fault") else _) = _
  simp only [hp,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

theorem caller_w_stored (s : Arm64.State) (d m : Fin 65536)
    (hp : s.mem.canRead (s.regs.read 11) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 11) = (BitVec.ofNat 16 d.val).signExtend 64)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hc : s.readVReg32 9 = 0x3f200000)
    (hr : (s.regs.read 20).truncate 32 = 4081#32)
    (hh : s.readVReg32 10 = 0x41200000)
    (ho : s.mem.canWrite (s.regs.read 12) 4=true) :
    let t := execWords (callerScalarGuardWords.take 10) s
    t.mem = s.mem.write32 (s.regs.read 12) (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) ∧
    t.regs.read 11 = s.regs.read 11+2#64 ∧
    t.regs.read 12 = s.regs.read 12+4#64 ∧ t.status=s.status := by
  let a := execWords (callerScalarGuardWords.take 9) s
  have V := caller_w_loaded s d m hp hd hm hc hr hh
  have F : a.mem=s.mem ∧ a.regs.read 11=s.regs.read 11+2#64 ∧
      a.regs.read 12=s.regs.read 12 ∧ a.status=s.status := by
    unfold a
    rw [show callerScalarGuardWords.take 9 =
      [0x78c0256a,0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21] by decide,
      exec_cons,caller_w_load s hp,exec_cons,prefix_sub]
    have frame (q : Arm64.State) :
        let t := execWords [0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21] q
        t.mem=q.mem ∧ t.regs.read 11=q.regs.read 11 ∧ t.regs.read 12=q.regs.read 12 ∧ t.status=q.status := by
      let b := execWords [0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa] q
      have B : b.mem=q.mem ∧ b.regs.read 11=q.regs.read 11 ∧ b.regs.read 12=q.regs.read 12 ∧ b.status=q.status :=
        ⟨rfl,rfl,rfl,rfl⟩
      change (execWords callerWSelectWords b).mem = _ ∧ _
      rw [compare_select]
      have C : (execWords [0x7a541142] b).mem=b.mem ∧
          (execWords [0x7a541142] b).regs=b.regs ∧ (execWords [0x7a541142] b).status=b.status := by
        rw [compare_effect]
        split <;> exact ⟨rfl,rfl,rfl⟩
      exact ⟨C.1.trans B.1, (congrArg (fun r => r.read 11) C.2.1).trans B.2.1,
        (congrArg (fun r => r.read 12) C.2.1).trans B.2.2.1,C.2.2.trans B.2.2.2⟩
    exact frame _
  have H : a.mem.canWrite (a.regs.read 12) 4=true := by rw [F.1,F.2.2.1]; exact ho
  have E : execWords (callerScalarGuardWords.take 10) s = execWords [0xbc004581] a := by
    unfold a
    rw [show callerScalarGuardWords.take 10 = (callerScalarGuardWords.take 9) ++ [0xbc004581] by decide]
    unfold execWords
    rw [List.foldl_append]
  dsimp only
  rw [E,caller_w_store a H]
  change a.mem.write32 (a.regs.read 12) (a.readVReg32 1) = _ ∧
    a.regs.read 11 = _ ∧ a.regs.read 12+4#64 = _ ∧ a.status = _
  rw [F.1,F.2.1,F.2.2.1,F.2.2.2,V]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms caller_w_stored

def callerWAdvanceWords := callerScalarGuardWords.drop 10

private theorem caller_w_decrement (s : Arm64.State) :
    execWords [0xf1000529] s =
      ((s.writeReg64 (.gpr 9) (s.regs.read 9-1#64)).setPState
        (AddWithCarry64 (s.regs.read 9) (~~~1#64) true).2).advancePC := by
  change ((s.writeReg64 (.gpr 9) (AddWithCarry64 (s.regs.read 9) (~~~1#64) true).1).setPState
    (AddWithCarry64 (s.regs.read 9) (~~~1#64) true).2).advancePC = _
  have H (a : BitVec 64) : (AddWithCarry64 a (~~~1#64) true).1=a-1#64 := by
    change ((1#65+((~~~1#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

theorem caller_w_advance (s : Arm64.State) (hp : s.pc=0x1028cc8) :
    let t := execWords callerWAdvanceWords s
    t.regs.read 9=s.regs.read 9-1#64 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 9=1 then 0x1028cd0 else 0x1028ca0) := by
  let a := ((s.writeReg64 (.gpr 9) (s.regs.read 9-1#64)).setPState
      (AddWithCarry64 (s.regs.read 9) (~~~1#64) true).2).advancePC
  have B (q : Arm64.State) : execWords [0x54fffea1] q =
      if !q.pstate.z then q.setPC (q.pc+(-44#64)) else q.advancePC := rfl
  have Z : a.pstate.z=(s.regs.read 9 == 1#64) := cmp64_zero _ _
  dsimp only
  rw [show callerWAdvanceWords=[0xf1000529,0x54fffea1] by decide,
    exec_cons,caller_w_decrement]
  change (execWords [0x54fffea1] a).regs.read 9 = _ ∧ _
  rw [B,Z]
  by_cases h : s.regs.read 9=1
  · have E : (s.regs.read 9 == 1#64)=true := beq_iff_eq.mpr h
    rw [E,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r hr
      change (if r=9 then _ else s.regs.read r)=_
      rw [ite_eq_right hr]
    · change s.pc+4#64+4#64=_
      rw [hp]; decide
  · have E : (s.regs.read 9 == 1#64)=false := Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e))
    rw [E,ite_eq_right h]
    refine ⟨rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r hr
      change (if r=9 then _ else s.regs.read r)=_
      rw [ite_eq_right hr]
    · change s.pc+4#64+(-44#64)=_
      rw [hp]; decide

/-- The compare/select pair preserves the loop-invariant registers. -/
theorem caller_w_select_frame (s : Arm64.State) :
    let t := execWords callerWSelectWords s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.status = s.status ∧
    (∀ r : BitVec 5, r ≠ 1 → t.readVReg128 r = s.readVReg128 r) ∧
    t.pc = s.pc + 8#64 := by
  dsimp only
  rw [compare_select, compare_effect]
  cases h : s.pstate.z <;> simp only [h,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] <;>
    refine ⟨rfl,rfl,rfl,?_,?_⟩
  all_goals
    first
    | intro r hr
      change (if r = 1 then _ else s.readVReg128 r) = _
      rw [ite_eq_right hr]
    | change s.pc + 4#64 + 4#64 = _
      bv_omega

#print axioms caller_w_select_frame

private theorem caller_w_prefix_frame (s : Arm64.State) :
    let t := execWords callerWPrefixWords s
    t.regs.read 9 = s.regs.read 9 ∧
    t.regs.read 20 = s.regs.read 20 ∧
    t.readVReg64 0 = s.readVReg64 0 ∧
    t.readVReg32 9 = s.readVReg32 9 ∧
    t.readVReg32 10 = s.readVReg32 10 ∧
    t.pc = s.pc + 24#64 := by
  dsimp only
  rw [show callerWPrefixWords = [0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa] by decide,
    exec_cons,prefix_sub]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  change s.pc+4#64+4#64+4#64+4#64+4#64+4#64 = _
  bv_omega

theorem caller_w_arithmetic_frame (s : Arm64.State) :
    let t := execWords ((callerScalarGuardWords.drop 1).take 8) s
    t.regs.read 9 = s.regs.read 9 ∧
    t.regs.read 20 = s.regs.read 20 ∧
    t.readVReg64 0 = s.readVReg64 0 ∧
    t.readVReg32 9 = s.readVReg32 9 ∧
    t.readVReg32 10 = s.readVReg32 10 ∧
    t.pc = s.pc + 32#64 := by
  dsimp only
  rw [show (callerScalarGuardWords.drop 1).take 8 = callerWPrefixWords ++ callerWSelectWords by decide]
  let a := execWords callerWPrefixWords s
  change (execWords callerWSelectWords a).regs.read 9 = _ ∧ _
  have P := caller_w_prefix_frame s
  have Q := caller_w_select_frame a
  refine ⟨(congrArg (fun r => r.read 9) Q.1).trans P.1,
    (congrArg (fun r => r.read 20) Q.1).trans P.2.1, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun v : BitVec 128 => v.truncate 64) (Q.2.2.2.1 0 (by decide))).trans P.2.2.1
  · exact (congrArg (fun v : BitVec 128 => v.truncate 32) (Q.2.2.2.1 9 (by decide))).trans P.2.2.2.1
  · exact (congrArg (fun v : BitVec 128 => v.truncate 32) (Q.2.2.2.1 10 (by decide))).trans P.2.2.2.2.1
  · change (execWords callerWSelectWords a).pc = _
    rw [Q.2.2.2.2]
    change (execWords callerWPrefixWords s).pc + 8#64 = _
    rw [P.2.2.2.2.2]
    bv_omega

#print axioms caller_w_arithmetic_frame

theorem caller_w_loaded_frame (s : Arm64.State)
    (hp : s.mem.canRead (s.regs.read 11) 2=true) :
    let t := execWords (callerScalarGuardWords.take 9) s
    t.regs.read 9 = s.regs.read 9 ∧
    t.regs.read 20 = s.regs.read 20 ∧
    t.readVReg64 0 = s.readVReg64 0 ∧
    t.readVReg32 9 = s.readVReg32 9 ∧
    t.readVReg32 10 = s.readVReg32 10 ∧
    t.pc = s.pc + 36#64 := by
  dsimp only
  rw [show callerScalarGuardWords.take 9 = [0x78c0256a] ++ ((callerScalarGuardWords.drop 1).take 8) by decide]
  rw [show ∀ (xs ys : List (BitVec 32)) (q : Arm64.State), execWords (xs ++ ys) q = execWords ys (execWords xs q) by intros; unfold execWords; rw [List.foldl_append], caller_w_load s hp]
  let a := ((s.writeReg64 (.gpr 11) (s.regs.read 11+2#64)).writeReg32
    (.gpr 10) ((s.mem.readSized .H16 true (s.regs.read 11)).truncate 32)).advancePC
  have F := caller_w_arithmetic_frame a
  refine ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2.1,?_⟩
  change (execWords ((callerScalarGuardWords.drop 1).take 8) a).pc = _
  rw [F.2.2.2.2.2]
  change s.pc+4#64+32#64 = _
  bv_omega

#print axioms caller_w_loaded_frame

theorem caller_w_stored_frame (s : Arm64.State)
    (hp : s.mem.canRead (s.regs.read 11) 2=true)
    (ho : s.mem.canWrite (s.regs.read 12) 4=true) :
    let t := execWords (callerScalarGuardWords.take 10) s
    t.regs.read 9 = s.regs.read 9 ∧
    t.regs.read 20 = s.regs.read 20 ∧
    t.readVReg64 0 = s.readVReg64 0 ∧
    t.readVReg32 9 = s.readVReg32 9 ∧
    t.readVReg32 10 = s.readVReg32 10 ∧
    t.pc = s.pc + 40#64 := by
  let a := execWords (callerScalarGuardWords.take 9) s
  have F := caller_w_loaded_frame s hp
  have H : a.mem=s.mem ∧ a.regs.read 12=s.regs.read 12 := by
    unfold a
    rw [show callerScalarGuardWords.take 9 =
      [0x78c0256a,0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21] by decide,
      exec_cons,caller_w_load s hp,exec_cons,prefix_sub]
    have frame (q : Arm64.State) :
        let t := execWords [0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21] q
        t.mem=q.mem ∧ t.regs.read 12=q.regs.read 12 := by
      let b := execWords [0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa] q
      have B : b.mem=q.mem ∧ b.regs.read 12=q.regs.read 12 := ⟨rfl,rfl⟩
      change (execWords callerWSelectWords b).mem = _ ∧ _
      have C := caller_w_select_frame b
      exact ⟨C.2.1.trans B.1,(congrArg (fun r => r.read 12) C.1).trans B.2⟩
    exact frame _
  have W : a.mem.canWrite (a.regs.read 12) 4=true := by rw [H.1,H.2]; exact ho
  have E : execWords (callerScalarGuardWords.take 10) s = execWords [0xbc004581] a := by
    unfold a
    rw [show callerScalarGuardWords.take 10 = (callerScalarGuardWords.take 9) ++ [0xbc004581] by decide]
    unfold execWords
    rw [List.foldl_append]
  dsimp only
  rw [E,caller_w_store a W]
  refine ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2.1,?_⟩
  change a.pc + 4#64 = _
  unfold a
  rw [F.2.2.2.2.2]
  bv_omega

#print axioms caller_w_stored_frame

/-- One complete iteration of the actual scalar denominator loop. -/
theorem caller_w_iteration (s : Arm64.State) (d m : Fin 65536)
    (pc : s.pc = 0x1028ca0)
    (hp : s.mem.canRead (s.regs.read 11) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 11) = (BitVec.ofNat 16 d.val).signExtend 64)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hc : s.readVReg32 9 = 0x3f200000)
    (hr : (s.regs.read 20).truncate 32 = 4081#32)
    (hh : s.readVReg32 10 = 0x41200000)
    (ho : s.mem.canWrite (s.regs.read 12) 4=true) :
    let t := execWords callerScalarGuardWords s
    t.mem = s.mem.write32 (s.regs.read 12) (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) ∧
    t.regs.read 11 = s.regs.read 11+2#64 ∧
    t.regs.read 12 = s.regs.read 12+4#64 ∧
    t.status = s.status ∧ t.regs.read 9 = s.regs.read 9-1#64 ∧
    t.regs.read 20 = s.regs.read 20 ∧
    t.readVReg64 0 = s.readVReg64 0 ∧
    t.readVReg32 9 = s.readVReg32 9 ∧
    t.readVReg32 10 = s.readVReg32 10 ∧
    t.pc = (if s.regs.read 9=1 then 0x1028cd0 else 0x1028ca0) := by
  let a := execWords (callerScalarGuardWords.take 10) s
  have S := caller_w_stored s d m hp hd hm hc hr hh ho
  have F := caller_w_stored_frame s hp ho
  have P : a.pc = 0x1028cc8 := by
    change (execWords (callerScalarGuardWords.take 10) s).pc = _
    rw [F.2.2.2.2.2,pc]
    decide
  have A := caller_w_advance a P
  have E : execWords callerScalarGuardWords s = execWords callerWAdvanceWords a := by
    unfold a
    unfold execWords callerWAdvanceWords
    rw [← List.foldl_append,List.take_append_drop]
  dsimp only
  rw [E]
  refine ⟨A.2.1.trans S.1,
    (A.2.2.2.1 11 (by decide)).trans S.2.1,
    (A.2.2.2.1 12 (by decide)).trans S.2.2.1,
    A.2.2.1.trans S.2.2.2, ?_,
    (A.2.2.2.1 20 (by decide)).trans F.2.1,
    (congrArg (fun v : BitVec 128 => v.truncate 64) (A.2.2.2.2.1 0)).trans F.2.2.1,
    (congrArg (fun v : BitVec 128 => v.truncate 32) (A.2.2.2.2.1 9)).trans F.2.2.2.1,
    (congrArg (fun v : BitVec 128 => v.truncate 32) (A.2.2.2.2.1 10)).trans F.2.2.2.2.1,?_⟩
  · rw [A.1]
    change (execWords (callerScalarGuardWords.take 10) s).regs.read 9 - 1#64 = _
    rw [F.1]
  · rw [A.2.2.2.2.2]
    change (if (execWords (callerScalarGuardWords.take 10) s).regs.read 9=1 then _ else _) = _
    rw [F.1]

#print axioms caller_w_iteration

end StereoApprox.Canonical
