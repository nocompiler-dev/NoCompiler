import CanonicalCallerWVectorLoop
import CanonicalCallerXVectorSetup

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem w_vector_setup_load (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 112#64)=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true) :
    execWords [0xa9472beb] s =
      ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
        (.gpr 10) (s.mem.read64 (s.sp+120#64))).advancePC := by
  change execLdp .W64 false (.gpr 11) (.gpr 10) (.Offset .sp 112#64) s = _
  unfold execLdp
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _) = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega,h0,h1]
  simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
    (.gpr 10) (s.mem.read64 (s.sp+112#64+8#64))).advancePC = _
  rw [show ∀ a : BitVec 64, a+112#64+8#64=a+120#64 by intro a; bv_omega]

theorem w_vector_setup_geometry (s : Arm64.State) :
    let t := execWords [0x9b1c296b,0x927d6d2a,0x9100216b] s
    t.regs.read 11=s.regs.read 10+s.regs.read 11*s.regs.read 28+8#64 ∧
    t.regs.read 10=s.regs.read 9 &&& 0x7ffffff8#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧ t.pc=s.pc+12#64 ∧
    (∀ r : BitVec 5, r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
  · change (AddWithCarry64 (s.regs.read 10+s.regs.read 11*s.regs.read 28) 8#64 false).1=_
    have H (v : BitVec 64) : (AddWithCarry64 v 8#64 false).1=v+8#64 := by
      change ((0#65+((8#64).zeroExtend 65+v.zeroExtend 65)).truncate 64)=_
      bv_decide
    rw [H]
  · change s.pc+4#64+4#64+4#64=_
    bv_omega
  · intro r h10 h11
    change (if r=11 then _ else if r=10 then _ else if r=11 then _ else s.regs.read r)=_
    rw [ite_eq_right h11,ite_eq_right h10,ite_eq_right h11]

theorem w_vector_setup_minimum (s : Arm64.State) (i : Nat) (hi : i<2) :
    lane64 ((execWords [0x4e080401] s).readVReg128 1) i=s.readVReg64 0 := by
  change lane64 (mapSimdLanes true 64 0#128 (fun _ => getSimdLane (s.readVReg128 0) 64 0)) i=_
  unfold lane64
  rw [getSimdLane_trunc64 (by decide),laneN_map (by decide),ite_eq_left (show i<(if true then 128 else 64)/64 from hi)]
  have H (v : BitVec 128) : BitVec.ofNat 64 ((getSimdLane v 64 0).toNat % 2^64)=v.truncate 64 := by
    have E : getSimdLane v 64 0=(v.truncate 64).zeroExtend 128 := by unfold getSimdLane; bv_decide
    rw [E,ofNat_zext64]
  exact H _

#print axioms w_vector_setup_load
#print axioms w_vector_setup_geometry
#print axioms w_vector_setup_minimum

theorem w_vector_setup_output (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 72#64)=true)
    (hr : s.mem.canRead (s.sp+72#64) 8=true) :
    execWords [0xf94027ec] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (s.sp+72#64))).advancePC := by
  change execLdr .W64 .X64 false (.gpr 12) (.Offset .sp 72#64) s=_
  unfold execLdr
  rw [ha]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (if !(s.mem.canRead (s.sp+72#64) 8) then _ else _) = _
  rw [hr]
  rfl

theorem w_vector_setup_copy_count (s : Arm64.State) :
    execWords [0xaa0a03ed] s=(s.writeReg64 (.gpr 13) (s.regs.read 10)).advancePC := by
  change (s.writeReg64 (.gpr 13) (0#64 ||| shiftVal .W64 (s.regs.read 10) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

theorem w_vector_setup_constants (s : Arm64.State)
    (ha : checkAddrSPAligned s (.Offset .sp 32#64)=true)
    (h0 : s.mem.canRead (s.sp+32#64) 16=true)
    (h1 : s.mem.canRead (s.sp+48#64) 16=true) :
    execWords [0xad414bf3] s=
      ((s.writeVReg128 19 (s.mem.read128 (s.sp+32#64))).writeVReg128 18
        (s.mem.read128 (s.sp+48#64))).advancePC := by
  change (if !checkAddrSPAligned s (.Offset .sp 32#64) then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+32#64) 16 && s.mem.canRead (s.sp+32#64+16#64) 16) then
    s.setStatus (.Exception "permission fault") else
    ((s.writeVReg128 19 (s.mem.read128 (s.sp+32#64))).writeVReg128 18 (s.mem.read128 (s.sp+32#64+16#64))).advancePC) = _
  simp only [ha,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [BitVec.add_assoc]
  change (if !(s.mem.canRead (s.sp+32#64) 16 && s.mem.canRead (s.sp+48#64) 16) then _ else _) = _
  simp only [h0,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

#print axioms w_vector_setup_output
#print axioms w_vector_setup_copy_count
#print axioms w_vector_setup_constants

def wSetupSource (s : Arm64.State) :=
  s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28
def wSetupOutput (s : Arm64.State) := s.mem.read64 (s.sp+72#64)-16#64

theorem w_vector_setup_prefix (s : Arm64.State) (hp : s.pc=0x1028bc0)
    (ha : checkAddrSPAligned s (.Offset .sp 112#64)=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true) :
    let t := execWords (callerWVectorSetupWords.take 4) s
    wVectorIn t=wSetupSource s ∧ t.regs.read 10=s.regs.read 9 &&& 0x7ffffff8#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧ t.pc=0x1028bd0 ∧
    (∀ r : BitVec 5, r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) := by
  let a := ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
        (.gpr 10) (s.mem.read64 (s.sp+120#64))).advancePC
  have A := w_vector_setup_geometry a
  dsimp only
  rw [show callerWVectorSetupWords.take 4=[0xa9472beb,0x9b1c296b,0x927d6d2a,0x9100216b] by decide,
    exec_cons,w_vector_setup_load s ha h0 h1]
  refine ⟨?_,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2.1,?_,?_,A.2.2.2.2.2.2.2⟩
  · unfold wVectorIn
    rw [A.1]
    change wSetupSource s+8#64-8#64=_
    bv_omega
  · rw [A.2.2.2.2.2.1]
    change s.pc+4#64+12#64=_
    rw [hp]; decide
  · intro r h10 h11
    rw [A.2.2.2.2.2.2.1 r h10 h11]
    change (if r=10 then _ else if r=11 then _ else s.regs.read r)=_
    rw [ite_eq_right h10,ite_eq_right h11]

theorem w_vector_setup_suffix (s : Arm64.State) (hp : s.pc=0x1028bd0)
    (ha : checkAddrSPAligned s (.Offset .sp 72#64)=true)
    (hb : checkAddrSPAligned s (.Offset .sp 32#64)=true)
    (h0 : s.mem.canRead (s.sp+72#64) 8=true)
    (h1 : s.mem.canRead (s.sp+32#64) 16=true)
    (h2 : s.mem.canRead (s.sp+48#64) 16=true) :
    let t := execWords (callerWVectorSetupWords.drop 4) s
    wVectorOut t=wSetupOutput s ∧ wVectorIn t=wVectorIn s ∧ t.regs.read 13=s.regs.read 10 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧ t.pc=0x1028be0 ∧
    (∀ r : BitVec 5, r≠12 → r≠13 → t.regs.read r=s.regs.read r) ∧
    (∀ i<2, lane64 (t.readVReg128 1) i=s.readVReg64 0) ∧
    t.readVReg128 19=s.mem.read128 (s.sp+32#64) ∧ t.readVReg128 18=s.mem.read128 (s.sp+48#64) ∧
    (∀ r : BitVec 5, r≠1 → r≠19 → r≠18 → t.readVReg128 r=s.readVReg128 r) := by
  let a := execWords [0x4e080401] s
  let b := (a.writeReg64 (.gpr 12) (a.mem.read64 (a.sp+72#64))).advancePC
  let c := (b.writeReg64 (.gpr 13) (b.regs.read 10)).advancePC
  have E : execWords (callerWVectorSetupWords.drop 4) s=
      ((c.writeVReg128 19 (c.mem.read128 (c.sp+32#64))).writeVReg128 18
        (c.mem.read128 (c.sp+48#64))).advancePC := by
    rw [show callerWVectorSetupWords.drop 4=[0x4e080401,0xf94027ec,0xaa0a03ed,0xad414bf3] by decide]
    simp only [exec_cons]
    rw [w_vector_setup_output a ha h0,w_vector_setup_copy_count b,w_vector_setup_constants c hb h1 h2]
  dsimp only
  rw [E]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,?_⟩
  · change s.pc+4#64+4#64+4#64+4#64=_
    rw [hp]; decide
  · intro r h12 h13
    change (if r=13 then _ else if r=12 then _ else s.regs.read r)=_
    rw [ite_eq_right h13,ite_eq_right h12]
  · intro i hi
    exact w_vector_setup_minimum s i hi
  · intro r h1 h19 h18
    change (if r=18 then _ else if r=19 then _ else if r=1 then _ else s.readVReg128 r)=_
    rw [ite_eq_right h18,ite_eq_right h19,ite_eq_right h1]

#print axioms w_vector_setup_prefix
#print axioms w_vector_setup_suffix

structure WVectorSetupInput (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : Arm64.State) : Prop where
  pc : s.pc=0x1028bc0
  widthReg : s.regs.read 9=BitVec.ofNat 64 width.val
  align : checkAddrSPAligned s (.Offset .sp 112#64)=true
  sourceStride : s.mem.canRead (s.sp+112#64) 8=true
  sourceBase : s.mem.canRead (s.sp+120#64) 8=true
  outputBase : s.mem.canRead (s.sp+72#64) 8=true
  placeholderRead : s.mem.canRead (s.sp+32#64) 16=true
  scaleRead : s.mem.canRead (s.sp+48#64) 16=true
  minimum : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16
  range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16
  scale : ∀ j<4, lane32 (s.mem.read128 (s.sp+48#64)) j=0x3f200000#32
  placeholder : ∀ j<4, lane32 (s.mem.read128 (s.sp+32#64)) j=0x41200000#32
  reads : ∀ j<2*(width.val/8), s.mem.canRead (wSetupSource s+BitVec.ofNat 64 (8*j)) 8=true
  values : ∀ j<8*(width.val/8), s.mem.read16 (wSetupSource s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val
  writes : ∀ j<2*(width.val/8), s.mem.canWrite (wSetupOutput s+BitVec.ofNat 64 (16*j)) 16=true
  separate : ∀ j<8*(width.val/8), ∀ k<width.val/8, ∀ i<2,
    32≤(wSetupSource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (wSetupOutput s+BitVec.ofNat 64 (32*k))).toNat

private theorem w_vector_setup_cut (s a t : Arm64.State)
    (ha : a=execWords (callerWVectorSetupWords.take 4) s)
    (ht : t=execWords (callerWVectorSetupWords.drop 4) a)
    (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (h : WVectorSetupInput width m src s) :
    WVectorHead m src (width.val/8) t ∧
    wVectorIn t=wSetupSource s ∧ wVectorOut t=wSetupOutput s ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    t.regs.read 10=BitVec.ofNat 64 (8*(width.val/8)) ∧
    (∀ r : BitVec 5, r≠10 → r≠11 → r≠12 → r≠13 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠1 → r≠19 → r≠18 → t.readVReg128 r=s.readVReg128 r) := by
  have A : wVectorIn a=wSetupSource s ∧ a.regs.read 10=s.regs.read 9 &&& 0x7ffffff8#64 ∧
      a.mem=s.mem ∧ a.status=s.status ∧ a.sp=s.sp ∧ a.pc=0x1028bd0 ∧
      (∀ r : BitVec 5, r≠10 → r≠11 → a.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) := by
    rw [ha]; exact w_vector_setup_prefix s h.pc h.align h.sourceStride h.sourceBase
  have B : wVectorOut t=wSetupOutput a ∧ wVectorIn t=wVectorIn a ∧ t.regs.read 13=a.regs.read 10 ∧
      t.mem=a.mem ∧ t.status=a.status ∧ t.sp=a.sp ∧ t.pc=0x1028be0 ∧
      (∀ r : BitVec 5, r≠12 → r≠13 → t.regs.read r=a.regs.read r) ∧
      (∀ i<2, lane64 (t.readVReg128 1) i=a.readVReg64 0) ∧
      t.readVReg128 19=a.mem.read128 (a.sp+32#64) ∧ t.readVReg128 18=a.mem.read128 (a.sp+48#64) ∧
      (∀ r : BitVec 5, r≠1 → r≠19 → r≠18 → t.readVReg128 r=a.readVReg128 r) := by
    rw [ht]
    apply w_vector_setup_suffix a A.2.2.2.2.2.1
    · change a.spAligned=true; rw [show a.spAligned=s.spAligned by unfold State.spAligned; rw [A.2.2.2.2.1]]; exact h.align
    · change a.spAligned=true; rw [show a.spAligned=s.spAligned by unfold State.spAligned; rw [A.2.2.2.2.1]]; exact h.align
    · rw [A.2.2.1,A.2.2.2.2.1]; exact h.outputBase
    · rw [A.2.2.1,A.2.2.2.2.1]; exact h.placeholderRead
    · rw [A.2.2.1,A.2.2.2.2.1]; exact h.scaleRead
  have In := B.2.1.trans A.1
  have Out : wVectorOut t=wSetupOutput s := by rw [B.1]; unfold wSetupOutput; rw [A.2.2.1,A.2.2.2.2.1]
  have M := B.2.2.2.1.trans A.2.2.1
  have Count : a.regs.read 10=BitVec.ofNat 64 (8*(width.val/8)) := by rw [A.2.1,h.widthReg]; exact x_setup_count_exact width
  have Regs : ∀ r : BitVec 5, r≠10 → r≠11 → r≠12 → r≠13 → t.regs.read r=s.regs.read r := by
    intro r h10 h11 h12 h13
    rw [B.2.2.2.2.2.2.2.1 r h12 h13,A.2.2.2.2.2.2.1 r h10 h11]
  have Vec : ∀ r : BitVec 5, r≠1 → r≠19 → r≠18 → t.readVReg128 r=s.readVReg128 r := by
    intro r h1 h19 h18
    rw [B.2.2.2.2.2.2.2.2.2.2.2 r h1 h19 h18,A.2.2.2.2.2.2.2 r]
  refine ⟨⟨B.2.2.2.2.2.2.1,B.2.2.1.trans Count,by have := width.isLt; omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    In,Out,M,B.2.2.2.2.1.trans A.2.2.2.1,B.2.2.2.2.2.1.trans A.2.2.2.2.1,?_,Regs,Vec⟩
  · intro j hj
    rw [B.2.2.2.2.2.2.2.2.1 j hj]
    change (a.readVReg128 0).truncate 64=_
    rw [A.2.2.2.2.2.2.2 0]
    exact h.minimum
  · intro j hj; rw [Vec 11 (by decide) (by decide) (by decide)]; exact h.offset j hj
  · intro j hj; rw [Vec 12 (by decide) (by decide) (by decide)]; exact h.range j hj
  · intro j hj; rw [B.2.2.2.2.2.2.2.2.2.2.1,A.2.2.1,A.2.2.2.2.1]; exact h.scale j hj
  · intro j hj; rw [B.2.2.2.2.2.2.2.2.2.1,A.2.2.1,A.2.2.2.2.1]; exact h.placeholder j hj
  · intro j hj; rw [M,In]; exact h.reads j hj
  · intro j hj; rw [M,In]; exact h.values j hj
  · intro j hj; rw [M,Out]; exact h.writes j hj
  · intro j hj k hk i hi; rw [In,Out]; exact h.separate j hj k hk i hi
  · rw [B.2.2.2.2.2.2.2.1 10 (by decide) (by decide),Count]

#print axioms w_vector_setup_cut

theorem w_vector_setup_exact (s : Arm64.State)
    (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (h : WVectorSetupInput width m src s) :
    let t := execWords callerWVectorSetupWords s
    WVectorHead m src (width.val/8) t ∧
    wVectorIn t=wSetupSource s ∧ wVectorOut t=wSetupOutput s ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.sp=s.sp ∧
    t.regs.read 10=BitVec.ofNat 64 (8*(width.val/8)) ∧
    (∀ r : BitVec 5, r≠10 → r≠11 → r≠12 → r≠13 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠1 → r≠19 → r≠18 → t.readVReg128 r=s.readVReg128 r) := by
  let a := execWords (callerWVectorSetupWords.take 4) s
  let t := execWords (callerWVectorSetupWords.drop 4) a
  have R := w_vector_setup_cut s a t rfl rfl width m src h
  have E : execWords callerWVectorSetupWords s=t := by
    unfold t a
    conv => lhs; rw [show callerWVectorSetupWords=callerWVectorSetupWords.take 4++callerWVectorSetupWords.drop 4 by decide]
    simp only [execWords,List.foldl_append]
  dsimp only
  rw [E]
  exact R

#print axioms w_vector_setup_exact

end StereoApprox.Canonical
