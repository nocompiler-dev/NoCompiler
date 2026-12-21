import CanonicalCallerGuard

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def fallbackRangeWords := (callerFallbackControlWords.drop 4).take 4

private theorem load_short (s : Arm64.State) (hr : s.mem.canRead (s.regs.read 10) 2=true) :
    execWords [0x78c0254c] s =
    ((s.writeReg64 (.gpr 10) (s.regs.read 10+2#64)).writeReg32
      (.gpr 12) ((s.mem.readSized .H16 true (s.regs.read 10)).truncate 32)).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 10) 2) then s.setStatus (.Exception "permission fault") else _) = _
  simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

private theorem subtract16 (s : Arm64.State) : execWords [0x5100418d] s =
    (s.writeReg32 (.gpr 13) (AddWithCarry32 ((s.regs.read 12).truncate 32) (~~~16#32) true).1).advancePC := by
  change execAddSubImm .W32 .SUB (.gpr 13) (.gpr 12) 16 false s = _
  have H : (s.readReg .W32 (.gpr 12)).truncate 32 = (s.regs.read 12).truncate 32 := by
    change (((s.regs.read 12).truncate 32).zeroExtend 64).truncate 32 = _
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  change (s.writeReg .W32 (.gpr 13) ((AddWithCarry32 ((s.regs.read 12).truncate 32) (~~~16#32) true).1.zeroExtend 64)).advancePC = _
  have T (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by simp
  unfold State.writeReg State.writeReg32
  rw [T]

private theorem compare4080 (s : Arm64.State) : execWords [0x713fc1bf] s =
    (s.setPState (AddWithCarry32 ((s.regs.read 13).truncate 32) (~~~4080#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 13) 4080 false s = _
  have H : (s.readReg .W32 (.gpr 13)).truncate 32 = (s.regs.read 13).truncate 32 := by
    change (((s.regs.read 13).truncate 32).zeroExtend 64).truncate 32 = _
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

private theorem branch_rejected (s : Arm64.State) : execWords [0x54fffcc8] s =
    if ConditionHolds .HI s.pstate then s.setPC (s.pc+(-104#64)) else s.advancePC := rfl

private theorem sub16_value (a : BitVec 32) : (AddWithCarry32 a (~~~16#32) true).1 = a-16 := by
  change ((1#33 + ((~~~16#32).zeroExtend 33 + a.zeroExtend 33)).truncate 32) = _
  bv_decide

private theorem cmp_hi (a : BitVec 32) :
    ConditionHolds .HI (AddWithCarry32 a (~~~4080#32) true).2 = decide (4080#32<a) := by
  change ((1#33 + ((~~~4080#32).zeroExtend 33 + a.zeroExtend 33)).msb &&
    !(((1#33 + ((~~~4080#32).zeroExtend 33 + a.zeroExtend 33)).truncate 32) == 0#32)) = _
  bv_decide

theorem caller_range_branch (s : Arm64.State) (d : Fin 65536) (hp : s.pc=0x1028f40)
    (hr : s.mem.canRead (s.regs.read 10) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 10) = (BitVec.ofNat 16 d.val).signExtend 64) :
    let t := execWords fallbackRangeWords s
    t.regs.read 12 = ((BitVec.ofNat 16 d.val).signExtend 32).zeroExtend 64 ∧
    t.regs.read 10 = s.regs.read 10+2#64 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    t.pc = if 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096
      then 0x1028f50 else 0x1028ee4 := by
  let a := ((s.writeReg64 (.gpr 10) (s.regs.read 10+2#64)).writeReg32
      (.gpr 12) ((s.mem.readSized .H16 true (s.regs.read 10)).truncate 32)).advancePC
  let b := (a.writeReg32 (.gpr 13) (AddWithCarry32 ((a.regs.read 12).truncate 32) (~~~16#32) true).1).advancePC
  let c := (b.setPState (AddWithCarry32 ((b.regs.read 13).truncate 32) (~~~4080#32) true).2).advancePC
  have A : (a.regs.read 12).truncate 32 = (BitVec.ofNat 16 d.val).signExtend 32 := by
    change (((s.mem.readSized .H16 true (s.regs.read 10)).truncate 32).zeroExtend 64).truncate 32 = _
    rw [hd]
    have H (v : BitVec 16) : (((v.signExtend 64).truncate 32).zeroExtend 64).truncate 32 = v.signExtend 32 := by bv_decide
    exact H _
  have B : (b.regs.read 13).truncate 32 = (BitVec.ofNat 16 d.val).signExtend 32-16 := by
    change (((AddWithCarry32 ((a.regs.read 12).truncate 32) (~~~16#32) true).1).zeroExtend 64).truncate 32 = _
    rw [A,sub16_value]
    simp
  have C : ConditionHolds .HI c.pstate = decide (¬ (16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096)) := by
    change ConditionHolds .HI (AddWithCarry32 ((b.regs.read 13).truncate 32) (~~~4080#32) true).2 = _
    rw [B,cmp_hi]
    exact caller_fallback_range d
  dsimp only
  rw [show fallbackRangeWords = [0x78c0254c,0x5100418d,0x713fc1bf,0x54fffcc8] by decide,
    exec_cons,load_short s hr,exec_cons,subtract16,exec_cons,compare4080]
  change (execWords [0x54fffcc8] c).regs.read 12 = _ ∧ _ 
  rw [branch_rejected,C]
  have D : c.regs.read 12 = ((BitVec.ofNat 16 d.val).signExtend 32).zeroExtend 64 := by
    change ((s.mem.readSized .H16 true (s.regs.read 10)).truncate 32).zeroExtend 64 = _
    rw [hd]
    have H (v : BitVec 16) : ((v.signExtend 64).truncate 32).zeroExtend 64 = (v.signExtend 32).zeroExtend 64 := by bv_decide
    exact H _
  split <;> rename_i h
  · refine ⟨D,rfl,rfl,rfl,?_⟩
    change s.pc+4#64+4#64+4#64+(-104#64) = _
    rw [hp]
    have hh : ¬ (16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096) := of_decide_eq_true h
    rw [ite_eq_right hh]; decide
  · refine ⟨D,rfl,rfl,rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64 = _
    rw [hp]
    have hh : 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096 := by
      exact Classical.byContradiction (fun hn => h (decide_eq_true hn))
    rw [ite_eq_left hh]; decide

theorem caller_range_frame (s : Arm64.State) (hr : s.mem.canRead (s.regs.read 10) 2=true) :
    let t := execWords fallbackRangeWords s
    (∀ r : BitVec 5, r≠10 → r≠12 → r≠13 → t.regs.read r=s.regs.read r) ∧
      (∀ r, t.readVReg64 r=s.readVReg64 r) := by
  dsimp only
  rw [show fallbackRangeWords = [0x78c0254c,0x5100418d,0x713fc1bf,0x54fffcc8] by decide,
    exec_cons,load_short s hr,exec_cons,subtract16,exec_cons,compare4080,branch_rejected]
  split <;> constructor
  all_goals try (intro r; rfl)
  all_goals
    intro r h10 h12 h13
    change (if r=13 then _ else if r=12 then _ else if r=10 then _ else s.regs.read r) = _
    rw [ite_eq_right h13,ite_eq_right h12,ite_eq_right h10]

theorem caller_range_prefix_frame (s : State) (hr : s.mem.canRead (s.regs.read 10) 2=true)
    (j : Fin 4) :
    let t := execWords (fallbackRangeWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show fallbackRangeWords.take 1=[0x78c0254c] by decide,load_short s hr]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show fallbackRangeWords.take 2=[0x78c0254c,0x5100418d] by decide,exec_cons,load_short s hr]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show fallbackRangeWords.take 3=[0x78c0254c,0x5100418d,0x713fc1bf] by decide,exec_cons,load_short s hr]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

end StereoApprox.Canonical
