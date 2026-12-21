import CanonicalConvertVectorRun

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem convert_setup_scale_load (s : Arm64.State)
    (h0 : s.mem.canRead (s.regs.read 7) 8=true)
    (h1 : s.mem.canRead (s.regs.read 7+8#64) 8=true) :
    execWords [0x6d4004e0] s=
      ((s.writeVReg64 0 (s.mem.read64 (s.regs.read 7))).writeVReg64 1
        (s.mem.read64 (s.regs.read 7+8#64))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 7+0#64) 8 && s.mem.canRead (s.regs.read 7+0#64+8#64) 8) then _ else _) = _
  rw [BitVec.add_zero,h0,h1]
  change ((s.writeVReg64 0 (s.mem.read64 (s.regs.read 7+0#64))).writeVReg64 1
    (s.mem.read64 (s.regs.read 7+0#64+8#64))).advancePC=_
  rw [BitVec.add_zero]

theorem convert_setup_scale_narrow (s : Arm64.State)
    (h0 : s.readVReg64 0=0x3fb0000000000000)
    (h1 : s.readVReg64 1=0) :
    (execWords [0x1e624000] s).readVReg32 0=0x3d800000 ∧
    (execWords [0x1e624021] s).readVReg32 1=0 := by
  constructor
  · change ((evalFpCvt64To32 (s.readVReg64 0)).zeroExtend 128).truncate 32=_
    rw [h0]; decide
  · change ((evalFpCvt64To32 (s.readVReg64 1)).zeroExtend 128).truncate 32=_
    rw [h1]; decide

theorem convert_setup_bias_broadcast (s : Arm64.State) (h : s.readVReg32 1=0)
    (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4e040422] s).readVReg128 2) i=0 ∧
    lane32 ((execWords [0x4e040423] s).readVReg128 3) i=0 := by
  have H : getSimdLane (s.readVReg128 1) 32 0=0 := by
    have E (v : BitVec 128) : getSimdLane v 32 0=(v.truncate 32).zeroExtend 128 := by
      unfold getSimdLane; bv_decide
    rw [E]
    change (s.readVReg32 1).zeroExtend 128=_
    rw [h]; rfl
  constructor <;> change lane32 (mapSimdLanes true 32 0#128 (fun _ => getSimdLane (s.readVReg128 1) 32 0)) i=0 <;>
    rw [H] <;> unfold lane32 <;> rw [getSimdLane_trunc32,laneN_map (by decide),ite_eq_left (show i<(if true then 128 else 64)/32 from hi)] <;> rfl

private theorem convert_sub8 (v : BitVec 32) : (AddWithCarry32 v (~~~8#32) true).1=v-8#32 := by
  change ((1#33+((~~~8#32).zeroExtend 33+v.zeroExtend 33)).truncate 32)=_
  bv_decide

private theorem convert_sxtw (v : BitVec 64) :
    evalBitfield .W64 .SBFM 0 v 0 31=(v.truncate 32).signExtend 64 := by
  change ((v >>> 0) &&& 0xffffffff#64) |||
    ((if v.getLsbD 31 then 0xffffffffffffffff#64 else 0#64) &&& ~~~0xffffffff#64)=_
  bv_decide

theorem convert_setup_width (s : Arm64.State) (width : Fin 2593)
    (hw : (s.regs.read 6).truncate 32=BitVec.ofNat 32 width.val) :
    ((execWords [0x510020ca] s).regs.read 10).truncate 32=BitVec.ofNat 32 width.val-8#32 ∧
    (execWords [0x93407ccb] s).regs.read 11=BitVec.ofNat 64 width.val := by
  constructor
  · change ((execAddSubImm .W32 .SUB (.gpr 10) (.gpr 6) 8 false s).regs.read 10).truncate 32 = _
    unfold execAddSubImm evalAddSub
    simp [State.readReg,State.readReg32,State.readReg64,State.writeReg,State.writeReg64,State.advancePC]
    change ((AddWithCarry32 ((s.regs.read 6).truncate 32) (~~~8#32) true).1.zeroExtend 64).truncate 32=_
    rw [hw,convert_sub8]
    simp
  · change evalBitfield .W64 .SBFM 0 (s.regs.read 6) 0 31=_
    rw [convert_sxtw,hw]
    have F : ∀ w : Fin 2593, (BitVec.ofNat 32 w.val).signExtend 64=BitVec.ofNat 64 w.val := by native_decide
    exact F width

#print axioms convert_setup_scale_load
#print axioms convert_setup_scale_narrow
#print axioms convert_setup_bias_broadcast
#print axioms convert_setup_width

private theorem convert_cmp_positive (v : BitVec 32) :
    ConditionHolds .LT (AddWithCarry32 v (~~~1#32) true).2=v.slt 1#32 := by
  dsimp [ConditionHolds,AddWithCarry32]
  bv_decide

theorem convert_row_entry (s : Arm64.State) (width : Fin 2593)
    (pc : s.pc=0x1415bc) (positive : 0<width.val)
    (hw : (s.regs.read 6).truncate 32=BitVec.ofNat 32 width.val) :
    let t := execWords convertRowEntryWords s
    t.regs.read 15=0 ∧ t.pc=0x14160c ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠15 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 6).truncate 32) (~~~1#32) true).2).advancePC
  have A : execWords [0x710004df] s=a := by
    change execAddSubImm .W32 .SUBS .xzr (.gpr 6) 1 false s=_
    have H : (s.readReg .W32 (.gpr 6)).truncate 32=(s.regs.read 6).truncate 32 := by
      change (((s.regs.read 6).truncate 32).zeroExtend 64).truncate 32=_
      simp
    unfold a execAddSubImm evalAddSub
    dsimp only
    rw [H]
    rfl
  have B : execWords [0x5400034b] a=if ConditionHolds .LT a.pstate then a.setPC (a.pc+104#64) else a.advancePC := rfl
  have C : ConditionHolds .LT a.pstate=false := by
    change ConditionHolds .LT (AddWithCarry32 ((s.regs.read 6).truncate 32) (~~~1#32) true).2=_
    rw [convert_cmp_positive,hw]
    have H : ∀ w : Fin 2593, 0<w.val → (BitVec.ofNat 32 w.val).slt 1#32=false := by native_decide
    exact H width positive
  let b := a.advancePC
  have D : execWords [0x2a1f03ef] b=(b.writeReg64 (.gpr 15) 0).advancePC := by
    change (b.writeReg .W32 (.gpr 15) (((0#64 ||| shiftVal .W32 0 .LSL 0).truncate 32).zeroExtend 64)).advancePC=_
    rw [show (0#64 ||| shiftVal .W32 0 .LSL 0)=0#64 by decide]
    rfl
  dsimp only
  rw [show convertRowEntryWords=[0x710004df,0x5400034b,0x2a1f03ef,0x14000011] by decide,exec_cons,A,exec_cons,B,C]
  simp only [Bool.false_eq_true,ite_false]
  rw [exec_cons,D]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+4#64+4#64+68#64=_
    rw [pc]; decide
  · intro r hr
    change (if r=15 then _ else s.regs.read r)=_
    rw [ite_eq_right hr]

#print axioms convert_row_entry

structure ConvertRowInput (width : Fin 2593) (src : Nat → Fin 65536) (s : Arm64.State) : Prop where
  pc : s.pc=0x1415bc
  widthReg : (s.regs.read 6).truncate 32=BitVec.ofNat 32 width.val
  limit : (s.regs.read 10).truncate 32=BitVec.ofNat 32 (width.val-8)
  scale : lane32 (s.readVReg128 0) 0=0x3d800000
  bias : ∀ j<4, lane32 (s.readVReg128 2) j=0
  separateBase : s.regs.read 0≠s.regs.read 4
  reads : ∀ j, j+8≤width.val → s.mem.canRead (convertBlockIn s j) 16=true
  values : ∀ j<width.val, s.mem.read16 (convertBlockIn s j)=BitVec.ofNat 16 (src j).val
  writes0 : ∀ j, j+8≤width.val → s.mem.canWrite (convertBlockOut s j) 16=true
  writes1 : ∀ j, j+8≤width.val → s.mem.canWrite (convertBlockOut s j+16#64) 16=true
  separate : ∀ j<width.val, ∀ k<2,
    4*width.val≤(convertBlockIn s j+BitVec.ofNat 64 k-s.regs.read 4).toNat

def convertVectorRowEntry (s : Arm64.State) :=
  execWords [0x2a0f03f0] (execWords [0x6b0a01ff,0x54fffded] (execWords convertRowEntryWords s))

private theorem convert_vector_row_entry_cut (s a b t : Arm64.State)
    (ha : a=execWords convertRowEntryWords s)
    (hb : b=execWords [0x6b0a01ff,0x54fffded] a)
    (ht : t=execWords [0x2a0f03f0] b)
    (width : Fin 2593) (src : Nat → Fin 65536) (h : ConvertRowInput width src s)
    (large : 8≤width.val) :
    ConvertVectorHead width.val 0 src t ∧ t.mem=s.mem ∧ t.status=s.status ∧ t.regs.read 4=s.regs.read 4 := by
  have A : a.regs.read 15=0 ∧ a.pc=0x14160c ∧ a.mem=s.mem ∧ a.status=s.status ∧ a.sp=s.sp ∧
      (∀ r : BitVec 5, r≠15 → a.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) := by
    rw [ha]; exact convert_row_entry s width h.pc (by omega) h.widthReg
  have B : b.regs=a.regs ∧ b.mem=a.mem ∧ b.status=a.status ∧ b.sp=a.sp ∧
      (∀ r : BitVec 5, b.readVReg128 r=a.readVReg128 r) ∧ b.pc=0x1415cc := by
    rw [hb]
    have R := convert_limit_bounded a 0 width.val A.2.1 (by omega) (by have := width.isLt; omega) A.1
      (by rw [A.2.2.2.2.2.1 10 (by decide)]; exact h.limit)
    dsimp only at R
    rw [ite_eq_left (by omega : 0≤width.val-8)] at R
    exact R
  have T : t.regs.read 16=((b.regs.read 15).truncate 32).zeroExtend 64 ∧
      t.mem=b.mem ∧ t.status=b.status ∧ t.sp=b.sp ∧
      (∀ r : BitVec 5, r≠16 → t.regs.read r=b.regs.read r) ∧
      (∀ r : BitVec 5, t.readVReg128 r=b.readVReg128 r) ∧ t.pc=0x1415d0 := by
    rw [ht]; exact convert_vector_copy_index b B.2.2.2.2.2
  have G (r : BitVec 5) (h15 : r≠15) (h16 : r≠16) : t.regs.read r=s.regs.read r := by
    rw [T.2.2.2.2.1 r h16,B.1,A.2.2.2.2.2.1 r h15]
  have V (r : BitVec 5) : t.readVReg128 r=s.readVReg128 r := by
    rw [T.2.2.2.2.2.1 r,B.2.2.2.2.1 r,A.2.2.2.2.2.2 r]
  have M := T.2.1.trans (B.2.1.trans A.2.2.1)
  have In (j : Nat) : convertBlockIn t j=convertBlockIn s j := by unfold convertBlockIn; rw [G 0 (by decide) (by decide)]
  have Out (j : Nat) : convertBlockOut t j=convertBlockOut s j := by unfold convertBlockOut; rw [G 4 (by decide) (by decide)]
  refine ⟨⟨T.2.2.2.2.2.2,?_,?_,?_,by omega,by have := width.isLt; omega,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    M,T.2.2.1.trans (B.2.2.1.trans A.2.2.2.1),G 4 (by decide) (by decide)⟩
  · rw [T.1,B.1,A.1]; rfl
  · rw [G 6 (by decide) (by decide)]; exact h.widthReg
  · rw [G 10 (by decide) (by decide)]; exact h.limit
  · rw [V 0]; exact h.scale
  · intro j hj; rw [V 2]; exact h.bias j hj
  · rw [G 0 (by decide) (by decide),G 4 (by decide) (by decide)]; exact h.separateBase
  · intro j hj; rw [M,In]; exact h.reads j hj
  · intro j hj; rw [M,In]; exact h.values j hj
  · intro j hj; rw [M,Out]; exact h.writes0 j hj
  · intro j hj; rw [M,Out]; exact h.writes1 j hj
  · intro j hj k hk; rw [In,G 4 (by decide) (by decide)]; exact h.separate j hj k hk

theorem convert_vector_row_from_entry (s : Arm64.State) (width : Fin 2593)
    (src : Nat → Fin 65536) (h : ConvertRowInput width src s) (large : 8≤width.val) :
    let t := convertRowRun width.val 0 (convertVectorRowEntry s)
    (∀ j<width.val, t.mem.read32 (s.regs.read 4+BitVec.ofNat 64 (4*j))=disparity32 (BitVec.ofNat 16 (src j).val)) ∧
    (∀ p, 4*width.val≤(p-s.regs.read 4).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x14162c ∧ t.status=s.status := by
  let a := execWords convertRowEntryWords s
  let b := execWords [0x6b0a01ff,0x54fffded] a
  let t := convertVectorRowEntry s
  have H := convert_vector_row_entry_cut s a b t rfl rfl rfl width src h large
  have R := convert_vector_row_exact width.val 0 src t H.1 (fun j hj => by omega)
  refine ⟨?_,?_,R.2.2.1,R.2.2.2.trans H.2.2.1⟩
  · intro j hj; rw [← H.2.2.2]; exact R.1 j hj
  · intro p hp; exact (R.2.1 p (by rw [H.2.2.2]; exact hp)).trans (congrArg (fun mem => mem.read8 p) H.2.1)

#print axioms convert_vector_row_from_entry

end StereoApprox.Canonical
