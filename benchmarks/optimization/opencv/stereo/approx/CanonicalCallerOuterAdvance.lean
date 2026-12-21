import CanonicalCallerELF
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem outer_increment (s : State) :
    execWords [0x9100079c] s=(s.writeReg64 (.gpr 28) (s.regs.read 28+1#64)).advancePC := by
  change (s.writeReg64 (.gpr 28) (AddWithCarry64 (s.regs.read 28) 1#64 false).1).advancePC=_
  have H (a : BitVec 64) : (AddWithCarry64 a 1#64 false).1=a+1#64 := by
    change ((0#65+(1#65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

private theorem outer_height_load (s : State) (hr : s.mem.canRead (s.regs.read 22+8#64) 4=true) :
    execWords [0xb9800ac8] s=(s.writeReg64 (.gpr 8) ((s.mem.read32 (s.regs.read 22+8#64)).signExtend 64)).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 22+8#64) 4) then s.setStatus (.Exception "permission fault") else _)=_
  rw [hr]
  rfl

private theorem outer_compare (s : State) :
    execWords [0xeb08039f] s=(s.setPState (AddWithCarry64 (s.regs.read 28) (~~~s.regs.read 8) true).2).advancePC := by
  change (s.setPState (AddWithCarry64 (s.regs.read 28) (~~~(s.regs.read 8 <<< 0)) true).2).advancePC=_
  rw [BitVec.shiftLeft_zero]

private theorem outer_cmp_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2=b.sle a := by
  dsimp [ConditionHolds,AddWithCarry64]
  bv_decide

private theorem outer_height_sign : ∀ h : Fin 2593,
    (BitVec.ofNat 32 h.val).signExtend 64=BitVec.ofNat 64 h.val := by native_decide

private theorem outer_unsigned_ofNat (n : Nat) (h : n<2^63) :
    (BitVec.ofNat 64 n).toInt=(n : Int) := by
  have H : (BitVec.ofNat 64 n).toNat=n := by simp [Nat.mod_eq_of_lt (show n<2^64 by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [H]; omega),H]

theorem caller_outer_advance (s : State) (height : Fin 2593) (row : Fin 2592)
    (pc : s.pc=0x1028b64)
    (hy : s.regs.read 28=BitVec.ofNat 64 row.val)
    (hr : s.mem.canRead (s.regs.read 22+8#64) 4=true)
    (hh : s.mem.read32 (s.regs.read 22+8#64)=BitVec.ofNat 32 height.val) :
    let t := execWords callerOuterAdvanceWords s
    t.regs.read 28=BitVec.ofNat 64 (row.val+1) ∧
    t.regs.read 8=BitVec.ofNat 64 height.val ∧
    t.pc=(if height.val≤row.val+1 then 0x1028f64 else 0x1028b74) ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧ t.status=s.status ∧ t.vregs=s.vregs ∧
    (∀ r : BitVec 5, r≠8 → r≠28 → t.regs.read r=s.regs.read r) := by
  let a := (s.writeReg64 (.gpr 28) (s.regs.read 28+1#64)).advancePC
  let b := (a.writeReg64 (.gpr 8) ((s.mem.read32 (s.regs.read 22+8#64)).signExtend 64)).advancePC
  let c := (b.setPState (AddWithCarry64 (b.regs.read 28) (~~~b.regs.read 8) true).2).advancePC
  have A : execWords [0xb9800ac8] a=b := outer_height_load a hr
  have B : b.regs.read 28=BitVec.ofNat 64 (row.val+1) := by
    change s.regs.read 28+1#64=_
    rw [hy,BitVec.ofNat_add]
  have C : b.regs.read 8=BitVec.ofNat 64 height.val := by
    change (s.mem.read32 (s.regs.read 22+8#64)).signExtend 64=_
    rw [hh,outer_height_sign]
  have D : ConditionHolds .GE c.pstate=decide (height.val≤row.val+1) := by
    change ConditionHolds .GE (AddWithCarry64 (b.regs.read 28) (~~~b.regs.read 8) true).2=_
    rw [outer_cmp_ge,B,C,BitVec.sle_eq_decide,
      outer_unsigned_ofNat _ (by have := height.isLt; omega),
      outer_unsigned_ofNat _ (by have := row.isLt; omega)]
    simp <;> omega
  have J : execWords [0x54001faa] c=if ConditionHolds .GE c.pstate then c.setPC (c.pc+1012#64) else c.advancePC := rfl
  dsimp only
  rw [show callerOuterAdvanceWords=[0x9100079c,0xb9800ac8,0xeb08039f,0x54001faa] by decide,
    exec_cons,outer_increment,exec_cons,A,exec_cons,outer_compare,J,D]
  by_cases last : height.val≤row.val+1
  · rw [show decide (height.val≤row.val+1)=true from decide_eq_true last,ite_eq_left last]
    refine ⟨B,C,?_,rfl,rfl,rfl,rfl,?_⟩
    · change s.pc+4#64+4#64+4#64+1012#64=_
      rw [pc]; decide
    · intro r h8 h28
      change (if r=8 then _ else if r=28 then _ else s.regs.read r)=_
      rw [ite_eq_right h8,ite_eq_right h28]
  · rw [show decide (height.val≤row.val+1)=false from decide_eq_false last,ite_eq_right last]
    refine ⟨B,C,?_,rfl,rfl,rfl,rfl,?_⟩
    · change s.pc+4#64+4#64+4#64+4#64=_
      rw [pc]; decide
    · intro r h8 h28
      change (if r=8 then _ else if r=28 then _ else s.regs.read r)=_
      rw [ite_eq_right h8,ite_eq_right h28]

private theorem outer_advance_prefix (s : State)
    (hr : s.mem.canRead (s.regs.read 22+8#64) 4=true) (j : Fin 4) :
    let t := execWords (callerOuterAdvanceWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := (s.writeReg64 (.gpr 28) (s.regs.read 28+1#64)).advancePC
  let b := (a.writeReg64 (.gpr 8) ((s.mem.read32 (s.regs.read 22+8#64)).signExtend 64)).advancePC
  have L : execWords [0xb9800ac8] a=b := outer_height_load a hr
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with h|h|h|h
  all_goals dsimp only; rw [h]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show callerOuterAdvanceWords.take 1=[0x9100079c] by decide,outer_increment]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show callerOuterAdvanceWords.take 2=[0x9100079c,0xb9800ac8] by decide,exec_cons,outer_increment,L]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show callerOuterAdvanceWords.take 3=[0x9100079c,0xb9800ac8,0xeb08039f] by decide,
      exec_cons,outer_increment,exec_cons,L,outer_compare]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

theorem caller_outer_advance_reach (s : State) (pc : s.pc=0x1028b64)
    (hr : s.status=.Running) (readHeight : s.mem.canRead (s.regs.read 22+8#64) 4=true)
    (code : ReferenceSliceCode s 0x1028b64 callerOuterAdvanceWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=execWords callerOuterAdvanceWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028b64 _ hr code (by decide) (by decide)
  intro j
  have F := outer_advance_prefix s readHeight ⟨j.val,by simpa [callerOuterAdvanceWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

#print axioms caller_outer_advance
#print axioms caller_outer_advance_reach
end StereoApprox.Canonical
