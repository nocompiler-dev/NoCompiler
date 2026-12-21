import CanonicalConvertVectorMemory

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem cmp_ge32 (a b : BitVec 32) :
    ConditionHolds .GE (AddWithCarry32 a (~~~b) true).2=b.sle a := by
  dsimp [ConditionHolds,AddWithCarry32]
  bv_decide

private theorem cmp_le32 (a b : BitVec 32) :
    ConditionHolds .LE (AddWithCarry32 a (~~~b) true).2=a.sle b := by
  dsimp [ConditionHolds,AddWithCarry32]
  bv_decide

private theorem compare_width (s : Arm64.State) :
    execWords [0x6b0601ff] s=(s.setPState
      (AddWithCarry32 ((s.regs.read 15).truncate 32) (~~~((s.regs.read 6).truncate 32)) true).2).advancePC := by
  change execAddSubShift .W32 .SUBS .xzr (.gpr 15) (.gpr 6) .LSL 0 s=_
  unfold execAddSubShift evalAddSub
  simp [shiftVal,shift32,State.readReg,State.readReg32,State.readReg64]
  rfl

private theorem compare_limit (s : Arm64.State) :
    execWords [0x6b0a01ff] s=(s.setPState
      (AddWithCarry32 ((s.regs.read 15).truncate 32) (~~~((s.regs.read 10).truncate 32)) true).2).advancePC := by
  change execAddSubShift .W32 .SUBS .xzr (.gpr 15) (.gpr 10) .LSL 0 s=_
  unfold execAddSubShift evalAddSub
  simp [shiftVal,shift32,State.readReg,State.readReg32,State.readReg64]
  rfl

private theorem advance_index (s : Arm64.State) :
    execWords [0x1100220f] s=
      (s.writeReg64 (.gpr 15) (((s.regs.read 16).truncate 32+8#32).zeroExtend 64)).advancePC := by
  change execAddSubImm .W32 .ADD (.gpr 15) (.gpr 16) 8 false s=_
  have H (a : BitVec 32) : (AddWithCarry32 a 8#32 false).1=a+8#32 := by
    change ((0#33+((8#32).zeroExtend 33+a.zeroExtend 33)).truncate 32)=_
    bv_decide
  unfold execAddSubImm evalAddSub
  simp [State.readReg,State.readReg32,State.readReg64,State.writeReg,H]

theorem convert_vector_advance (s : Arm64.State) (hp : s.pc=0x141600) :
    let t := execWords (convertVectorControlWords.take 3) s
    t.regs.read 15=((s.regs.read 16).truncate 32+8#32).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠15 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if ((s.regs.read 6).truncate 32).sle ((s.regs.read 16).truncate 32+8#32)
      then 0x14162c else 0x14160c) := by
  let a := (s.writeReg64 (.gpr 15) (((s.regs.read 16).truncate 32+8#32).zeroExtend 64)).advancePC
  let b := (a.setPState (AddWithCarry32 ((a.regs.read 15).truncate 32) (~~~((a.regs.read 6).truncate 32)) true).2).advancePC
  have B : execWords [0x5400012a] b=if ConditionHolds .GE b.pstate then b.setPC (b.pc+36#64) else b.advancePC := rfl
  have C : ConditionHolds .GE b.pstate=((s.regs.read 6).truncate 32).sle ((s.regs.read 16).truncate 32+8#32) := by
    change ConditionHolds .GE (AddWithCarry32 (((s.regs.read 16).truncate 32+8#32).zeroExtend 64 |>.truncate 32)
      (~~~((s.regs.read 6).truncate 32)) true).2=_
    rw [cmp_ge32]
    simp
  dsimp only
  rw [show convertVectorControlWords.take 3=[0x1100220f,0x6b0601ff,0x5400012a] by decide,exec_cons,advance_index,exec_cons,compare_width,B,C]
  split <;> refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
  · intro r hr; change (if r=15 then _ else s.regs.read r)=_; rw [ite_eq_right hr]
  · change s.pc+4#64+4#64+36#64=_; rw [hp]; decide
  · intro r hr; change (if r=15 then _ else s.regs.read r)=_; rw [ite_eq_right hr]
  · change s.pc+4#64+4#64+4#64=_; rw [hp]; decide

private theorem limit_dispatch_frame (s a : Arm64.State) (c : Bool)
    (F : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧ a.sp=s.sp ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧ a.pc=s.pc+4#64)
    (hp : s.pc=0x14160c) :
    let t := if c then a.setPC (a.pc+(-68#64)) else a.advancePC
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if c then 0x1415cc else 0x141614) := by
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,State.advancePC,State.setPC,State.readVReg128] <;> refine ⟨F.1,F.2.1,F.2.2.1,F.2.2.2.1,F.2.2.2.2.1,?_⟩
  · change a.pc+4#64=_; rw [F.2.2.2.2.2,hp]; decide
  · change a.pc+(-68#64)=_; rw [F.2.2.2.2.2,hp]; decide

theorem convert_vector_limit_dispatch (s : Arm64.State) (hp : s.pc=0x14160c) :
    let t := execWords [0x6b0a01ff,0x54fffded] s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if ((s.regs.read 15).truncate 32).sle ((s.regs.read 10).truncate 32) then 0x1415cc else 0x141614) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 15).truncate 32) (~~~((s.regs.read 10).truncate 32)) true).2).advancePC
  have B : execWords [0x54fffded] a=if ConditionHolds .LE a.pstate then a.setPC (a.pc+(-68#64)) else a.advancePC := rfl
  have C : ConditionHolds .LE a.pstate=((s.regs.read 15).truncate 32).sle ((s.regs.read 10).truncate 32) := cmp_le32 _ _
  dsimp only
  rw [exec_cons,compare_limit,B,C]
  have F : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧ a.sp=s.sp ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧ a.pc=s.pc+4#64 :=
    ⟨rfl,rfl,rfl,rfl,fun _ => rfl,rfl⟩
  exact limit_dispatch_frame s a _ F hp

#print axioms convert_vector_advance
#print axioms convert_vector_limit_dispatch

theorem convert_vector_rewind (s : Arm64.State) (hp : s.pc=0x141614)
    (nonzero : (s.regs.read 15).truncate 32≠0)
    (separate : s.regs.read 0≠s.regs.read 4) :
    let t := execWords [0x340000cf,0xeb04001f,0x2a0a03f0,0x54fffd81] s
    t.regs.read 16=((s.regs.read 10).truncate 32).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠16 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1415d0 := by
  have A : execWords [0x340000cf] s=s.advancePC := by
    change (if (((s.regs.read 15).truncate 32).zeroExtend 64 == 0#64) then s.setPC (s.pc+24#64) else s.advancePC)=_
    have H : (((s.regs.read 15).truncate 32).zeroExtend 64 == 0#64)=false := by
      apply Bool.eq_false_iff.mpr
      intro e
      apply nonzero
      have E := congrArg (fun v : BitVec 64 => v.truncate 32) (beq_iff_eq.mp e)
      simpa using E
    rw [H]
    rfl
  let a := s.advancePC
  let b := (a.setPState (AddWithCarry64 (a.regs.read 0) (~~~a.regs.read 4) true).2).advancePC
  have B : execWords [0xeb04001f] a=b := by
    change (a.setPState (AddWithCarry64 (a.regs.read 0) (~~~(a.regs.read 4 <<< 0)) true).2).advancePC=_
    rw [BitVec.shiftLeft_zero]
  let c := (b.writeReg64 (.gpr 16) ((b.regs.read 10).truncate 32 |>.zeroExtend 64)).advancePC
  have C : execWords [0x2a0a03f0] b=c := by
    change (b.writeReg .W32 (.gpr 16)
      (((0#64 ||| shiftVal .W32 (((b.regs.read 10).truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64)).advancePC=_
    unfold c
    simp [shiftVal,shift32,State.writeReg]
  have D : execWords [0x54fffd81] c=if !c.pstate.z then c.setPC (c.pc+(-80#64)) else c.advancePC := rfl
  have Z : c.pstate.z=(s.regs.read 0 == s.regs.read 4) := cmp64_zero _ _
  dsimp only
  rw [exec_cons,A,exec_cons,B,exec_cons,C,D,Z,show (s.regs.read 0 == s.regs.read 4)=false from
    Bool.eq_false_iff.mpr (fun e => separate (beq_iff_eq.mp e))]
  refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
  · intro r hr
    change (if r=16 then _ else s.regs.read r)=_
    rw [ite_eq_right hr]
  · change s.pc+4#64+4#64+4#64+(-80#64)=_
    rw [hp]; decide

#print axioms convert_vector_rewind

theorem convert_vector_copy_index (s : Arm64.State) (pc : s.pc=0x1415cc) :
    let t := execWords [0x2a0f03f0] s
    t.regs.read 16=((s.regs.read 15).truncate 32).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠16 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1415d0 := by
  have E : execWords [0x2a0f03f0] s=(s.writeReg64 (.gpr 16) ((s.regs.read 15).truncate 32 |>.zeroExtend 64)).advancePC := by
    change (s.writeReg .W32 (.gpr 16)
      (((0#64 ||| shiftVal .W32 (((s.regs.read 15).truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64)).advancePC=_
    simp [shiftVal,shift32,State.writeReg]
  rw [E]
  refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
  · intro r hr; change (if r=16 then _ else s.regs.read r)=_; rw [ite_eq_right hr]
  · change s.pc+4#64=_; rw [pc]; decide

#print axioms convert_vector_copy_index

private theorem sle_nat32 (a b : Nat) (ha : a<2^31) (hb : b<2^31) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b)=decide (a≤b) := by
  unfold BitVec.sle
  rw [BitVec.toInt_eq_toNat_of_lt (by simp [Nat.mod_eq_of_lt (show a<2^32 by omega)]; omega),
    BitVec.toInt_eq_toNat_of_lt (by simp [Nat.mod_eq_of_lt (show b<2^32 by omega)]; omega)]
  simp [Nat.mod_eq_of_lt (show a<2^32 by omega),Nat.mod_eq_of_lt (show b<2^32 by omega)]

theorem convert_advance_bounded (s : Arm64.State) (i width : Nat)
    (pc : s.pc=0x141600) (bound : i+8≤width) (hw : width≤2592)
    (index : s.regs.read 16=BitVec.ofNat 64 i)
    (widthReg : (s.regs.read 6).truncate 32=BitVec.ofNat 32 width) :
    let t := execWords (convertVectorControlWords.take 3) s
    t.regs.read 15=BitVec.ofNat 64 (i+8) ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠15 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if i+8=width then 0x14162c else 0x14160c) := by
  have A := convert_vector_advance s pc
  have I : (s.regs.read 16).truncate 32+8#32=BitVec.ofNat 32 (i+8) := by
    rw [index,BitVec.ofNat_add]; simp
  have C : ((s.regs.read 6).truncate 32).sle ((s.regs.read 16).truncate 32+8#32)=decide (i+8=width) := by
    rw [widthReg,I,sle_nat32 _ _ (by omega) (by omega)]
    by_cases e : i+8=width
    · rw [e]; simp
    · simp [e,show ¬width≤i+8 by omega]
  refine ⟨?_,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1,?_⟩
  · rw [A.1,I]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show i+8<2^32 by omega),Nat.mod_eq_of_lt (show i+8<2^64 by omega)]
  · rw [A.2.2.2.2.2.2,C]
    by_cases e : i+8=width <;> simp [e]

theorem convert_limit_bounded (s : Arm64.State) (i width : Nat)
    (pc : s.pc=0x14160c) (bound : i≤width) (hw : width≤2592)
    (index : s.regs.read 15=BitVec.ofNat 64 i)
    (limit : (s.regs.read 10).truncate 32=BitVec.ofNat 32 (width-8)) :
    let t := execWords [0x6b0a01ff,0x54fffded] s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if i≤width-8 then 0x1415cc else 0x141614) := by
  have A := convert_vector_limit_dispatch s pc
  have C : ((s.regs.read 15).truncate 32).sle ((s.regs.read 10).truncate 32)=decide (i≤width-8) := by
    rw [index,limit]
    have E : (BitVec.ofNat 64 i).truncate 32=BitVec.ofNat 32 i := by simp
    rw [E,sle_nat32 _ _ (by omega) (by omega)]
  refine ⟨A.1,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2.1,?_⟩
  rw [A.2.2.2.2.2,C]
  by_cases e : i≤width-8 <;> simp [e]

#print axioms convert_advance_bounded
#print axioms convert_limit_bounded

def convertTailControl (i width : Nat) (s : Arm64.State) :=
  if i+8=width then s else
    let a := execWords [0x6b0a01ff,0x54fffded] s
    if i+8≤width-8 then execWords [0x2a0f03f0] a
    else execWords [0x340000cf,0xeb04001f,0x2a0a03f0,0x54fffd81] a

private theorem convert_tail_control_cut (s a t : Arm64.State) (i width : Nat)
    (ha : a=execWords [0x6b0a01ff,0x54fffded] s)
    (ht : t=if i+8≤width-8 then execWords [0x2a0f03f0] a
      else execWords [0x340000cf,0xeb04001f,0x2a0a03f0,0x54fffd81] a)
    (bound : i+8<width) (hw : width≤2592)
    (pc : s.pc=0x14160c)
    (index : s.regs.read 15=BitVec.ofNat 64 (i+8))
    (limit : (s.regs.read 10).truncate 32=BitVec.ofNat 32 (width-8))
    (separate : s.regs.read 0≠s.regs.read 4) :
    t.regs.read 16=BitVec.ofNat 64 (min (i+8) (width-8)) ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠16 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1415d0 := by
  have A : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧ a.sp=s.sp ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧
      a.pc=(if i+8≤width-8 then 0x1415cc else 0x141614) := by
    rw [ha]; exact convert_limit_bounded s (i+8) width pc (by omega) hw index limit
  by_cases h : i+8≤width-8
  · rw [ite_eq_left h] at ht
    have B : t.regs.read 16=((a.regs.read 15).truncate 32).zeroExtend 64 ∧
        t.mem=a.mem ∧ t.status=a.status ∧ t.sp=a.sp ∧
        (∀ r : BitVec 5, r≠16 → t.regs.read r=a.regs.read r) ∧
        (∀ r : BitVec 5, t.readVReg128 r=a.readVReg128 r) ∧ t.pc=0x1415d0 := by
      rw [ht]; exact convert_vector_copy_index a (A.2.2.2.2.2.trans (ite_eq_left h))
    refine ⟨?_,B.2.1.trans A.2.1,B.2.2.1.trans A.2.2.1,B.2.2.2.1.trans A.2.2.2.1,?_,?_,B.2.2.2.2.2.2⟩
    · rw [B.1,A.1,index,Nat.min_eq_left h]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show i+8<2^32 by omega),Nat.mod_eq_of_lt (show i+8<2^64 by omega)]
    · intro r hr; rw [B.2.2.2.2.1 r hr,A.1]
    · intro r; rw [B.2.2.2.2.2.1 r,A.2.2.2.2.1 r]
  · rw [ite_eq_right h] at ht
    have NZ : (a.regs.read 15).truncate 32≠0 := by
      rw [A.1,index]
      intro E
      have E' := congrArg BitVec.toNat E
      simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show i+8<2^32 by omega),Nat.mod_eq_of_lt (show i+8<2^64 by omega)] at E'
    have B : t.regs.read 16=((a.regs.read 10).truncate 32).zeroExtend 64 ∧
        t.mem=a.mem ∧ t.status=a.status ∧ t.sp=a.sp ∧
        (∀ r : BitVec 5, r≠16 → t.regs.read r=a.regs.read r) ∧
        (∀ r : BitVec 5, t.readVReg128 r=a.readVReg128 r) ∧ t.pc=0x1415d0 := by
      rw [ht]; exact convert_vector_rewind a (A.2.2.2.2.2.trans (ite_eq_right h)) NZ (by rw [A.1]; exact separate)
    refine ⟨?_,B.2.1.trans A.2.1,B.2.2.1.trans A.2.2.1,B.2.2.2.1.trans A.2.2.2.1,?_,?_,B.2.2.2.2.2.2⟩
    · rw [B.1,A.1,limit,Nat.min_eq_right (by omega)]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show width-8<2^32 by omega),Nat.mod_eq_of_lt (show width-8<2^64 by omega)]
    · intro r hr; rw [B.2.2.2.2.1 r hr,A.1]
    · intro r; rw [B.2.2.2.2.2.1 r,A.2.2.2.2.1 r]

theorem convert_tail_control (s : Arm64.State) (i width : Nat)
    (bound : i+8<width) (hw : width≤2592)
    (pc : s.pc=0x14160c)
    (index : s.regs.read 15=BitVec.ofNat 64 (i+8))
    (limit : (s.regs.read 10).truncate 32=BitVec.ofNat 32 (width-8))
    (separate : s.regs.read 0≠s.regs.read 4) :
    let t := convertTailControl i width s
    t.regs.read 16=BitVec.ofNat 64 (min (i+8) (width-8)) ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠16 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1415d0 := by
  dsimp only [convertTailControl]
  rw [ite_eq_right (by omega : i+8≠width)]
  exact convert_tail_control_cut s _ _ i width rfl rfl bound hw pc index limit separate

#print axioms convert_tail_control

end StereoApprox.Canonical
