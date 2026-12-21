import CanonicalCallerWCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem w_dispatch_carry (v : BitVec 32) :
    (AddWithCarry32 v (~~~8#32) true).2.c=decide (8≤v.toNat) := by
  change (1#33+((~~~8#32).zeroExtend 33+v.zeroExtend 33)).msb=decide (8#32≤v)
  bv_decide

private theorem w_dispatch_count (s : Arm64.State) :
    execWords [0x2a0303e9] s=
      (s.writeReg64 (.gpr 9) ((s.regs.read 3).truncate 32 |>.zeroExtend 64)).advancePC := by
  change (s.writeReg .W32 (.gpr 9)
    (((0#64 ||| shiftVal .W32 (((s.regs.read 3).truncate 32).zeroExtend 64) .LSL 0).truncate 32).zeroExtend 64)).advancePC=_
  simp [shiftVal,shift32,State.writeReg]

theorem w_dispatch_frame (s : Arm64.State) (hp : s.pc=0x1028ba0) :
    let t := execWords callerWDispatchWords s
    t.regs.read 9=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if 8≤((s.regs.read 3).truncate 32).toNat then 0x1028bc0 else 0x1028bac) := by
  let a := (s.writeReg64 (.gpr 9) ((s.regs.read 3).truncate 32 |>.zeroExtend 64)).advancePC
  let b := (a.setPState (AddWithCarry32 ((a.regs.read 3).truncate 32) (~~~8#32) true).2).advancePC
  have E : execWords [0x7100207f] a=b := by
    change execAddSubImm .W32 .SUBS .xzr (.gpr 3) 8 false a = _
    have H : (a.readReg .W32 (.gpr 3)).truncate 32 = (a.regs.read 3).truncate 32 := by
      change (((a.regs.read 3).truncate 32).zeroExtend 64).truncate 32=_
      simp
    unfold b execAddSubImm evalAddSub
    dsimp only
    rw [H]
    rfl
  have B : execWords [0x540000c2] b=if b.pstate.c then b.setPC (b.pc+24#64) else b.advancePC := rfl
  have C : b.pstate.c=decide (8≤((s.regs.read 3).truncate 32).toNat) := w_dispatch_carry _
  dsimp only
  rw [show callerWDispatchWords=[0x2a0303e9,0x7100207f,0x540000c2] by decide,exec_cons,w_dispatch_count,exec_cons,E,B,C]
  by_cases h : 8≤((s.regs.read 3).truncate 32).toNat
  · rw [show decide (8≤((s.regs.read 3).truncate 32).toNat)=true from decide_eq_true h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r h9; change (if r=9 then _ else s.regs.read r)=_; rw [ite_eq_right h9]
    · change s.pc+4#64+4#64+24#64=_; rw [hp]; decide
  · rw [show decide (8≤((s.regs.read 3).truncate 32).toNat)=false from decide_eq_false h,ite_eq_right h]
    refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r h9; change (if r=9 then _ else s.regs.read r)=_; rw [ite_eq_right h9]
    · change s.pc+4#64+4#64+4#64=_; rw [hp]; decide

theorem w_small_setup (s : Arm64.State) (hp : s.pc=0x1028bac) :
    let t := execWords callerWSmallWords s
    t.regs.read 10=0 ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1028c78 := by
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
  · change 0#64 ||| shiftVal .W64 0 .LSL 0=_
    decide
  · intro r h10; change (if r=10 then _ else s.regs.read r)=_; rw [ite_eq_right h10]
  · change s.pc+4#64+200#64=_
    rw [hp]; decide

#print axioms w_dispatch_frame
#print axioms w_small_setup

structure WPreparationInput (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : Arm64.State) : Prop where
  pc : s.pc=0x1028ba0
  widthReg : (s.regs.read 3).truncate 32=BitVec.ofNat 32 width.val
  align : checkAddrSPAligned s (.Offset .sp 112#64)=true
  stack0 : s.mem.canRead (s.sp+112#64) 8=true
  stack1 : s.mem.canRead (s.sp+120#64) 8=true
  stackOutput : s.mem.canRead (s.sp+72#64) 8=true
  stackPlaceholder : s.mem.canRead (s.sp+32#64) 16=true
  stackScale : s.mem.canRead (s.sp+48#64) 16=true
  output : wSetupOutput s=s.regs.read 23
  minimum : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  scalarScale : s.readVReg32 9=0x3f200000
  scalarRange : (s.regs.read 20).truncate 32=4081#32
  scalarPlaceholder : s.readVReg32 10=0x41200000
  offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16
  range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16
  scale : ∀ j<4, lane32 (s.mem.read128 (s.sp+48#64)) j=0x3f200000#32
  placeholder : ∀ j<4, lane32 (s.mem.read128 (s.sp+32#64)) j=0x41200000#32
  reads : ∀ j<width.val, s.mem.canRead (wSetupSource s+BitVec.ofNat 64 (2*j)) 2=true
  values : ∀ j<width.val, s.mem.read16 (wSetupSource s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val
  writes : ∀ j<width.val, s.mem.canWrite (s.regs.read 23+BitVec.ofNat 64 (4*j)) 4=true
  vectorReads : ∀ j<2*(width.val/8), s.mem.canRead (wSetupSource s+BitVec.ofNat 64 (8*j)) 8=true
  vectorWrites : ∀ j<2*(width.val/8), s.mem.canWrite (s.regs.read 23+BitVec.ofNat 64 (16*j)) 16=true
  separate : ∀ j<width.val, ∀ i<2,
    4*width.val≤(wSetupSource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-s.regs.read 23).toNat
  stackSeparate : ∀ off : Nat, off=112 ∨ off=120 → ∀ i<8,
    4*width.val≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-s.regs.read 23).toNat

private theorem w_prepare_small_cut (s d a : Arm64.State)
    (hd : d=execWords callerWDispatchWords s) (ha : a=execWords callerWSmallWords d)
    (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (h : WPreparationInput width m src s) (small : width.val<8) :
    WScalarSetupInput m src width.val 0x1028c78 a ∧ a.mem=s.mem ∧
    a.status=s.status ∧ a.regs.read 23=s.regs.read 23 ∧ a.regs.read 10=0 := by
  have D : d.regs.read 9=BitVec.ofNat 64 width.val ∧
      d.mem=s.mem ∧ d.status=s.status ∧ d.sp=s.sp ∧
      (∀ r : BitVec 5, r≠9 → d.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, d.readVReg128 r=s.readVReg128 r) ∧ d.pc=0x1028bac := by
    have R : d.regs.read 9=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
        d.mem=s.mem ∧ d.status=s.status ∧ d.sp=s.sp ∧
        (∀ r : BitVec 5, r≠9 → d.regs.read r=s.regs.read r) ∧
        (∀ r : BitVec 5, d.readVReg128 r=s.readVReg128 r) ∧
        d.pc=(if 8≤((s.regs.read 3).truncate 32).toNat then 0x1028bc0 else 0x1028bac) := by
      rw [hd]; exact w_dispatch_frame s h.pc
    rw [h.widthReg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width.val<2^32 by omega),
      ite_eq_right (by omega : ¬8≤width.val)] at R
    refine ⟨?_,R.2⟩
    rw [R.1]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show width.val<2^32 by omega),
      Nat.mod_eq_of_lt (show width.val<2^64 by omega)]
  have A : a.regs.read 10=0 ∧ a.mem=d.mem ∧ a.status=d.status ∧ a.sp=d.sp ∧
      (∀ r : BitVec 5, r≠10 → a.regs.read r=d.regs.read r) ∧
      (∀ r : BitVec 5, a.readVReg128 r=d.readVReg128 r) ∧ a.pc=0x1028c78 := by
    rw [ha]; exact w_small_setup d D.2.2.2.2.2.2
  have M := A.2.1.trans D.2.1
  have Sp := A.2.2.2.1.trans D.2.2.2.1
  have G (r : BitVec 5) (h9 : r≠9) (h10 : r≠10) : a.regs.read r=s.regs.read r :=
    (A.2.2.2.2.1 r h10).trans (D.2.2.2.2.1 r h9)
  have V (r : BitVec 5) : a.readVReg128 r=s.readVReg128 r :=
    (A.2.2.2.2.2.1 r).trans (D.2.2.2.2.2.1 r)
  have Source : wSetupSource a=wSetupSource s := by unfold wSetupSource; rw [M,Sp,G 28 (by decide) (by decide)]
  have R23 := G 23 (by decide) (by decide)
  refine ⟨⟨A.2.2.2.2.2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,M,A.2.2.1.trans D.2.2.1,R23,A.1⟩
  · change a.spAligned=true; unfold State.spAligned; rw [Sp]; exact h.align
  · rw [M,Sp]; exact h.stack0
  · rw [M,Sp]; exact h.stack1
  · rw [A.1,A.2.2.2.2.1 9 (by decide),D.1]; bv_omega
  · change (a.readVReg128 0).truncate 64=_
    rw [V 0]; exact h.minimum
  · change (a.readVReg128 9).truncate 32=_
    rw [V 9]; exact h.scalarScale
  · rw [G 20 (by decide) (by decide)]; exact h.scalarRange
  · change (a.readVReg128 10).truncate 32=_
    rw [V 10]; exact h.scalarPlaceholder
  · intro j hj; rw [M,Source,A.1]; simpa using h.reads j hj
  · intro j hj; rw [M,Source,A.1]; simpa using h.values j hj
  · intro j hj; rw [M,R23,A.1]; simpa using h.writes j hj
  · intro j hj k hk i hi
    rw [Source,R23,A.1]
    simp only [show (0 : BitVec 64) <<< 1=0 by decide,show (0 : BitVec 64) <<< 2=0 by decide]
    rw [show wSetupSource s+(0 : BitVec 64)=wSetupSource s by bv_omega,show s.regs.read 23+(0 : BitVec 64)=s.regs.read 23 by bv_omega]
    have H := h.separate j hj i hi
    have E : wSetupSource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
        (s.regs.read 23+BitVec.ofNat 64 (4*k))=
        (wSetupSource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-s.regs.read 23)-BitVec.ofNat 64 (4*k) := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have := (wSetupSource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-s.regs.read 23).isLt
    omega

#print axioms w_prepare_small_cut

def wPreparation (width : Nat) (s : Arm64.State) : Arm64.State :=
  let d := execWords callerWDispatchWords s
  if width<8 then runN wStep width (execWords callerScalarSetupWords (execWords callerWSmallWords d))
  else
    let a := execWords callerWVectorSetupWords d
    let b := runN wVectorStep (width/8) a
    if width%8=0 then execWords callerVectorTailWords b
    else runN wStep (width%8) (wTailEntry b)

theorem w_preparation_small_exact (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : Arm64.State) (h : WPreparationInput width m src s)
    (positive : 0<width.val) (small : width.val<8) :
    let t := wPreparation width.val s
    (∀ j<width.val, t.mem.read32 (s.regs.read 23+BitVec.ofNat 64 (4*j))=
      fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) ∧
    (∀ p, 4*width.val≤(p-s.regs.read 23).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028cd0 ∧ t.status=s.status := by
  let d := execWords callerWDispatchWords s
  let a := execWords callerWSmallWords d
  let b := execWords callerScalarSetupWords a
  have H := w_prepare_small_cut s d a rfl rfl width m src h small
  have B := w_scalar_setup_exact m src width.val a H.1
  have N : width.val=width.val-1+1 := by omega
  have K : WLoopHead m src (width.val-1+1) b := by rw [← N]; exact B.1
  have R := w_loop_exact m src (width.val-1) b K (by omega)
  have O : wBase b=s.regs.read 23 := by
    rw [B.2.2.2,H.2.2.2.1,H.2.2.2.2]
    bv_omega
  dsimp only [wPreparation]
  rw [ite_eq_left small]
  change (∀ j<width.val, (runN wStep width.val b).mem.read32 _=_) ∧ _
  have E : runN wStep width.val b=runN wStep (width.val-1+1) b := congrArg (fun n => runN wStep n b) N
  rw [E,← O,← H.2.1,← B.2.1]
  refine ⟨fun j hj => R.1.outputs j (by omega),fun p hp => R.1.other p (by omega),R.2.1,
    R.2.2.2.trans (B.2.2.1.trans H.2.2.1)⟩

#print axioms w_preparation_small_exact

end StereoApprox.Canonical
