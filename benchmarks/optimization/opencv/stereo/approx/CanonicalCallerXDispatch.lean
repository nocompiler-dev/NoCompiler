import CanonicalCallerXCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem x_dispatch_carry (v : BitVec 32) :
    (AddWithCarry32 v (~~~8#32) true).2.c=(decide (8≤v.toNat)) := by
  change (1#33+((~~~8#32).zeroExtend 33+v.zeroExtend 33)).msb=decide (8#32≤v)
  bv_decide

theorem x_dispatch (s : Arm64.State) (hp : s.pc=0x1028a14) :
    let t := execWords callerXDispatchWords s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if 8≤((s.regs.read 21).truncate 32).toNat then 0x1028a34 else 0x1028a1c) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 21).truncate 32) (~~~8#32) true).2).advancePC
  have E : execWords [0x710022bf] s=a := by
    change execAddSubImm .W32 .SUBS .xzr (.gpr 21) 8 false s = _
    have H : (s.readReg .W32 (.gpr 21)).truncate 32 = (s.regs.read 21).truncate 32 := by
      change (((s.regs.read 21).truncate 32).zeroExtend 64).truncate 32 = _
      simp
    unfold a execAddSubImm evalAddSub
    dsimp only
    rw [H]
    rfl
  have B : execWords [0x540000e2] a=if a.pstate.c then a.setPC (a.pc+28#64) else a.advancePC := rfl
  have C : a.pstate.c=decide (8≤((s.regs.read 21).truncate 32).toNat) := x_dispatch_carry _
  dsimp only
  rw [show callerXDispatchWords=[0x710022bf,0x540000e2] by decide,exec_cons,E,B,C]
  by_cases h : 8≤((s.regs.read 21).truncate 32).toNat
  · rw [show decide (8≤((s.regs.read 21).truncate 32).toNat)=true from decide_eq_true h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
    change s.pc+4#64+28#64=_
    rw [hp]; decide
  · rw [show decide (8≤((s.regs.read 21).truncate 32).toNat)=false from decide_eq_false h,ite_eq_right h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
    change s.pc+4#64+4#64=_
    rw [hp]; decide

theorem x_small_setup (s : Arm64.State) (hp : s.pc=0x1028a1c) :
    let t := execWords callerXSmallWords s
    t.regs.read 8=0 ∧ t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.pc=0x1028aa0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · change 0#64 ||| shiftVal .W64 0 .LSL 0=_
    decide
  · change s.pc+4#64+128#64=_
    rw [hp]; decide

#print axioms x_dispatch
#print axioms x_small_setup

/-- The entry to the X array computation after the scalar center conversion. -/
def xPreparation (width : Nat) (s : Arm64.State) : Arm64.State :=
  let d := execWords callerXDispatchWords s
  if width<8 then runN xStep width (execWords callerXSmallWords d)
  else
    let a := execWords callerXVectorSetupWords d
    let b := runN xVectorStep (width/8) a
    if width%8=0 then execWords callerXVectorTailWords b
    else runN xStep (width%8) (xTailEntry b)

private theorem x_small_exact_cut (width : Fin 2593) (n : Nat) (s d a : Arm64.State)
    (hd : d=execWords callerXDispatchWords s)
    (ha : a=execWords callerXSmallWords d)
    (size : width.val=n+1) (small : width.val<8)
    (pc : s.pc=0x1028a14)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (h21 : (s.regs.read 21).truncate 32=BitVec.ofNat 32 width.val)
    (center : s.readVReg32 0=center32 width.val)
    (writes : ∀ j<width.val, s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true) :
    let t := runN xStep (n+1) a
    (∀ j<width.val, t.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-s.regs.read 19).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  have D : d.regs=s.regs ∧ d.mem=s.mem ∧ d.status=s.status ∧
      (∀ r : BitVec 5, d.readVReg128 r=s.readVReg128 r) ∧ d.pc=0x1028a1c := by
    have R : d.regs=s.regs ∧ d.mem=s.mem ∧ d.status=s.status ∧
      (∀ r : BitVec 5, d.readVReg128 r=s.readVReg128 r) ∧
      d.pc=(if 8≤((s.regs.read 21).truncate 32).toNat then 0x1028a34 else 0x1028a1c) := by
      rw [hd]; exact x_dispatch s pc
    rw [h21,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width.val<2^32 by omega),ite_eq_right (by omega : ¬8≤width.val)] at R
    exact R
  have A : a.regs.read 8=0 ∧ a.regs.read 19=d.regs.read 19 ∧ a.regs.read 20=d.regs.read 20 ∧
      a.readVReg32 0=d.readVReg32 0 ∧ a.mem=d.mem ∧ a.status=d.status ∧ a.pc=0x1028aa0 := by
    rw [ha]; exact x_small_setup d D.2.2.2.2
  have M := A.2.2.2.2.1.trans D.2.1
  have O : xOut a=s.regs.read 19 := by unfold xOut; rw [A.1,A.2.1,D.1]; simp
  have H : XLoopHead width 0 (n+1) a := by
    refine ⟨A.2.2.2.2.2.2,A.1,?_,?_,by omega,?_⟩
    · rw [A.2.2.1,D.1,hw]
    · rw [A.2.2.2.1]
      change (d.readVReg128 0).truncate 32=_
      rw [D.2.2.2.1 0]; exact center
    · intro j hj; rw [M,O]; exact writes j (by omega)
  have R := x_loop_exact width 0 n a H
  refine ⟨?_,?_,R.2.1,R.2.2.2.trans (A.2.2.2.2.2.1.trans D.2.2.1)⟩
  · intro j hj
    rw [← O,R.1.outputs j (by omega),Nat.zero_add]
  · intro p hp
    rw [← M]
    apply R.1.other
    rw [O]
    omega

#print axioms x_small_exact_cut

theorem x_small_exact (width : Fin 2593) (s : Arm64.State)
    (positive : 0<width.val) (small : width.val<8)
    (pc : s.pc=0x1028a14)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (h21 : (s.regs.read 21).truncate 32=BitVec.ofNat 32 width.val)
    (center : s.readVReg32 0=center32 width.val)
    (writes : ∀ j<width.val, s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true) :
    let t := xPreparation width.val s
    (∀ j<width.val, t.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-s.regs.read 19).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  let d := execWords callerXDispatchWords s
  let a := execWords callerXSmallWords d
  have size : width.val=width.val-1+1 := by omega
  have R := x_small_exact_cut width (width.val-1) s d a rfl rfl size small pc hw h21 center writes
  dsimp only [xPreparation]
  rw [ite_eq_left small]
  have E : runN xStep width.val a=runN xStep (width.val-1+1) a := congrArg (fun n => runN xStep n a) size
  change (∀ j<width.val, (runN xStep width.val a).mem.read32 _=_) ∧ _
  rw [E]
  exact R

#print axioms x_small_exact

private theorem x_large_exact_cut (width : Fin 2593) (s d a : Arm64.State)
    (hd : d=execWords callerXDispatchWords s)
    (ha : a=execWords callerXVectorSetupWords d)
    (large : 8≤width.val) (pc : s.pc=0x1028a14)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (h21 : (s.regs.read 21).truncate 32=BitVec.ofNat 32 width.val)
    (center : s.readVReg32 0=center32 width.val)
    (hr : s.mem.canRead 0x1002530 16=true)
    (hv : s.mem.read128 0x1002530=0x00000003000000020000000100000000#128)
    (writes : ∀ j<width.val, s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true)
    (blocks : ∀ j<2*(width.val/8), s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (16*j)) 16=true) :
    let b := runN xVectorStep (width.val/8) a
    let t := if width.val%8=0 then execWords callerXVectorTailWords b
      else runN xStep (width.val%8) (xTailEntry b)
    (∀ j<width.val, t.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-s.regs.read 19).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  have D : d.regs=s.regs ∧ d.mem=s.mem ∧ d.status=s.status ∧
      (∀ r : BitVec 5, d.readVReg128 r=s.readVReg128 r) ∧ d.pc=0x1028a34 := by
    have R : d.regs=s.regs ∧ d.mem=s.mem ∧ d.status=s.status ∧
      (∀ r : BitVec 5, d.readVReg128 r=s.readVReg128 r) ∧
      d.pc=(if 8≤((s.regs.read 21).truncate 32).toNat then 0x1028a34 else 0x1028a1c) := by
      rw [hd]; exact x_dispatch s pc
    rw [h21,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width.val<2^32 by omega),ite_eq_left large] at R
    exact R
  have H : d.regs.read 20=BitVec.ofNat 64 width.val := by rw [D.1,hw]
  have C : d.readVReg32 0=center32 width.val := by
    change (d.readVReg128 0).truncate 32=_
    rw [D.2.2.2.1 0]; exact center
  have A : XVectorHead width.val 0 (width.val/8) a ∧ xVectorOut a=d.regs.read 19 ∧
    a.mem=d.mem ∧ a.status=d.status ∧ a.regs.read 8=BitVec.ofNat 64 (8*(width.val/8)) ∧
    a.regs.read 19=d.regs.read 19 ∧ a.regs.read 20=d.regs.read 20 ∧ a.readVReg32 0=d.readVReg32 0 := by
    rw [ha]; exact x_vector_setup d width D.2.2.2.2 H C
      (by rw [D.2.1]; exact hr) (by rw [D.2.1]; exact hv)
      (fun j hj => by rw [D.2.1,D.1]; exact blocks j hj)
  have O : xVectorOut a=s.regs.read 19 := by rw [A.2.1,D.1]
  have M : a.mem=s.mem := A.2.2.1.trans D.2.1
  have Status : a.status=s.status := A.2.2.2.1.trans D.2.2.1
  have G : width.val/8=(width.val/8-1)+1 := by omega
  let g := width.val/8-1
  have K : XVectorHead width.val 0 (g+1) a := by rw [← G]; exact A.1
  have B : xVectorOut a=a.regs.read 19 := A.2.1.trans A.2.2.2.2.2.1.symm
  have I : a.regs.read 8=BitVec.ofNat 64 (8*(g+1)) := by rw [← G]; exact A.2.2.2.2.1
  have W : a.regs.read 20=BitVec.ofNat 64 width.val := A.2.2.2.2.2.2.1.trans H
  have Z : a.readVReg32 0=center32 width.val := A.2.2.2.2.2.2.2.trans C
  have P : ∀ j<width.val, a.mem.canWrite (xVectorOut a+BitVec.ofNat 64 (4*j)) 4=true := by
    intro j hj; rw [M,O]; exact writes j hj
  dsimp only
  by_cases r : width.val%8=0
  · rw [ite_eq_left r]
    have size : 8*(g+1)=width.val := by omega
    have R := x_vector_only_exact width g a K size (by rw [← size]; exact I) W
    rw [← O,← M,← Status]
    rw [G]
    exact R
  · rw [ite_eq_right r]
    let n := width.val%8-1
    have N : width.val%8=n+1 := by omega
    have size : 8*(g+1)+(n+1)=width.val := by omega
    have R := x_vector_scalar_exact width g n a K size B I W Z P
    rw [← O,← M,← Status,G,N]
    exact R

#print axioms x_large_exact_cut

theorem x_preparation_exact (width : Fin 2593) (s : Arm64.State)
    (positive : 0<width.val) (pc : s.pc=0x1028a14)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (h21 : (s.regs.read 21).truncate 32=BitVec.ofNat 32 width.val)
    (center : s.readVReg32 0=center32 width.val)
    (hr : s.mem.canRead 0x1002530 16=true)
    (hv : s.mem.read128 0x1002530=0x00000003000000020000000100000000#128)
    (writes : ∀ j<width.val, s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true)
    (blocks : ∀ j<2*(width.val/8), s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (16*j)) 16=true) :
    let t := xPreparation width.val s
    (∀ j<width.val, t.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-s.regs.read 19).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  by_cases small : width.val<8
  · exact x_small_exact width s positive small pc hw h21 center writes
  · let d := execWords callerXDispatchWords s
    let a := execWords callerXVectorSetupWords d
    have R := x_large_exact_cut width s d a rfl rfl (by omega) pc hw h21 center hr hv writes blocks
    dsimp only [xPreparation]
    rw [ite_eq_right small]
    exact R

#print axioms x_preparation_exact

end StereoApprox.Canonical
