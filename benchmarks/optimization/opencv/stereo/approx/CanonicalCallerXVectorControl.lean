import CanonicalCallerXVector

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem x_vector_count (s : Arm64.State) :
    execWords [0xf100214a] s =
      ((s.writeReg64 (.gpr 10) (s.regs.read 10-8#64)).setPState
        (AddWithCarry64 (s.regs.read 10) (~~~8#64) true).2).advancePC := by
  change ((s.writeReg64 (.gpr 10) (AddWithCarry64 (s.regs.read 10) (~~~8#64) true).1).setPState
    (AddWithCarry64 (s.regs.read 10) (~~~8#64) true).2).advancePC = _
  have H (a : BitVec 64) : (AddWithCarry64 a (~~~8#64) true).1=a-8#64 := by
    change ((1#65+((~~~8#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

private theorem x_vector_pointer (s : Arm64.State) :
    execWords [0x91008129] s =
      (s.writeReg64 (.gpr 9) (s.regs.read 9+32#64)).advancePC := by
  change (s.writeReg64 (.gpr 9) (AddWithCarry64 (s.regs.read 9) 32#64 false).1).advancePC=_
  have H (a : BitVec 64) : (AddWithCarry64 a 32#64 false).1=a+32#64 := by
    change ((0#65+((32#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

theorem x_vector_advance (s : Arm64.State) (hp : s.pc=0x1028a78) :
    let t := execWords (callerXVectorWords.drop 6) s
    t.regs.read 10=s.regs.read 10-8#64 ∧ t.regs.read 9=s.regs.read 9+32#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠2 → t.readVReg128 r=s.readVReg128 r) ∧
    (∀ i<4, lane32 (t.readVReg128 2) i =
      lane32 (s.readVReg128 2) i+lane32 (s.readVReg128 4) i) ∧
    t.pc=(if s.regs.read 10=8 then 0x1028a88 else 0x1028a60) := by
  let a := execWords [0x4ea48442] s
  let b := ((a.writeReg64 (.gpr 10) (a.regs.read 10-8#64)).setPState
        (AddWithCarry64 (a.regs.read 10) (~~~8#64) true).2).advancePC
  let c := (b.writeReg64 (.gpr 9) (b.regs.read 9+32#64)).advancePC
  have E : execWords (callerXVectorWords.drop 6) s=execWords [0x54fffee1] c := by
    rw [show callerXVectorWords.drop 6=[0x4ea48442,0xf100214a,0x91008129,0x54fffee1] by decide]
    simp only [exec_cons,x_vector_count,x_vector_pointer]
    rfl
  have B : execWords [0x54fffee1] c=if !c.pstate.z then c.setPC (c.pc+(-36#64)) else c.advancePC := rfl
  have Z : c.pstate.z=(s.regs.read 10 == 8#64) := cmp64_zero _ _
  have A : ∀ i<4, lane32 (a.readVReg128 2) i =
      lane32 (s.readVReg128 2) i+lane32 (s.readVReg128 4) i := by
    intro i hi
    exact x_vector_add_lane _ _ i hi
  have F : ∀ r : BitVec 5, r≠2 → a.readVReg128 r=s.readVReg128 r := by
    intro r hr
    change (if r=2 then _ else s.readVReg128 r)=_
    rw [ite_eq_right hr]
  dsimp only
  rw [E,B,Z]
  by_cases h : s.regs.read 10=8
  · rw [show (s.regs.read 10 == 8#64)=true from beq_iff_eq.mpr h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,rfl,?_,F,A,?_⟩
    · intro r h10 h9
      change (if r=9 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h9,ite_eq_right h10]
    · change s.pc+4#64+4#64+4#64+4#64=_
      rw [hp]; decide
  · rw [show (s.regs.read 10 == 8#64)=false from Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e)),ite_eq_right h]
    refine ⟨rfl,rfl,rfl,rfl,?_,F,A,?_⟩
    · intro r h10 h9
      change (if r=9 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h9,ite_eq_right h10]
    · change s.pc+4#64+4#64+4#64+(-36#64)=_
      rw [hp]; decide

#print axioms x_vector_advance

private def XPrefixFrame (s t : Arm64.State) : Prop :=
    t.mem=s.mem ∧ t.status=s.status ∧ t.regs=s.regs ∧ t.pc=s.pc+4#64 ∧
    (∀ r : BitVec 5, r≠5 → r≠6 → t.readVReg128 r=s.readVReg128 r)

private theorem x_prefix_single (s : Arm64.State) :
    XPrefixFrame s (execWords [0x6e21d845] s) ∧
    XPrefixFrame s (execWords [0x4ea38446] s) ∧
    XPrefixFrame s (execWords [0x6e21d8c6] s) ∧
    XPrefixFrame s (execWords [0x4ea1d4a5] s) ∧
    XPrefixFrame s (execWords [0x4ea1d4c6] s) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,?_⟩,⟨rfl,rfl,rfl,rfl,?_⟩,⟨rfl,rfl,rfl,rfl,?_⟩,
    ⟨rfl,rfl,rfl,rfl,?_⟩,⟨rfl,rfl,rfl,rfl,?_⟩⟩
  all_goals intro r h5 h6
  · change (if r=5 then _ else s.readVReg128 r)=_; rw [ite_eq_right h5]
  · change (if r=6 then _ else s.readVReg128 r)=_; rw [ite_eq_right h6]
  · change (if r=6 then _ else s.readVReg128 r)=_; rw [ite_eq_right h6]
  · change (if r=5 then _ else s.readVReg128 r)=_; rw [ite_eq_right h5]
  · change (if r=6 then _ else s.readVReg128 r)=_; rw [ite_eq_right h6]

private theorem x_prefix_compose (s a b c d e : Arm64.State)
    (A : XPrefixFrame s a) (B : XPrefixFrame a b) (C : XPrefixFrame b c)
    (D : XPrefixFrame c d) (E : XPrefixFrame d e) :
    e.mem=s.mem ∧ e.status=s.status ∧ e.regs=s.regs ∧
    e.pc=s.pc+20#64 ∧
    (∀ r : BitVec 5, r≠5 → r≠6 → e.readVReg128 r=s.readVReg128 r) := by
  refine ⟨E.1.trans (D.1.trans (C.1.trans (B.1.trans A.1))),
    E.2.1.trans (D.2.1.trans (C.2.1.trans (B.2.1.trans A.2.1))),
    E.2.2.1.trans (D.2.2.1.trans (C.2.2.1.trans (B.2.2.1.trans A.2.2.1))),?_,?_⟩
  · rw [E.2.2.2.1,D.2.2.2.1,C.2.2.2.1,B.2.2.2.1,A.2.2.2.1]
    bv_omega
  · intro r h5 h6
    rw [E.2.2.2.2 r h5 h6,D.2.2.2.2 r h5 h6,C.2.2.2.2 r h5 h6,
      B.2.2.2.2 r h5 h6,A.2.2.2.2 r h5 h6]

theorem x_vector_prefix_frame (s : Arm64.State) :
    let t := execWords (callerXVectorWords.take 5) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.regs=s.regs ∧
    t.pc=s.pc+20#64 ∧
    (∀ r : BitVec 5, r≠5 → r≠6 → t.readVReg128 r=s.readVReg128 r) := by
  let a := execWords [0x6e21d845] s
  let b := execWords [0x4ea38446] a
  let c := execWords [0x6e21d8c6] b
  let d := execWords [0x4ea1d4a5] c
  let e := execWords [0x4ea1d4c6] d
  have R := x_prefix_compose s a b c d e (x_prefix_single s).1 (x_prefix_single a).2.1
    (x_prefix_single b).2.2.1 (x_prefix_single c).2.2.2.1 (x_prefix_single d).2.2.2.2
  dsimp only
  rw [show callerXVectorWords.take 5=[0x6e21d845,0x4ea38446,0x6e21d8c6,0x4ea1d4a5,0x4ea1d4c6] by decide]
  simp only [exec_cons]
  exact R

#print axioms x_vector_prefix_frame

theorem x_vector_store_frame (s : Arm64.State)
    (h0 : s.mem.canWrite (xVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 9) 16=true) :
    let t := execWords [0xad3f9925] s
    t.status=s.status ∧ t.regs=s.regs ∧ t.pc=s.pc+4#64 ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) := by
  rw [x_vector_store s h0 h1]
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

#print axioms x_vector_store_frame

theorem x_vector_tail_dispatch (s : Arm64.State) (hp : s.pc=0x1028a88) :
    let t := execWords callerXVectorTailWords s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 8=s.regs.read 20 then 0x1028ab8 else 0x1028a90) := by
  let a := (s.setPState (AddWithCarry64 (s.regs.read 8) (~~~s.regs.read 20) true).2).advancePC
  have E : execWords [0xeb14011f] s=a := by
    change (s.setPState (AddWithCarry64 (s.regs.read 8) (~~~(s.regs.read 20 <<< 0)) true).2).advancePC = _
    rw [BitVec.shiftLeft_zero]
  have B : execWords [0x54000160] a=if a.pstate.z then a.setPC (a.pc+44#64) else a.advancePC := rfl
  have Z : a.pstate.z=(s.regs.read 8 == s.regs.read 20) := cmp64_zero _ _
  dsimp only
  rw [show callerXVectorTailWords=[0xeb14011f,0x54000160] by decide,exec_cons,E,B,Z]
  by_cases h : s.regs.read 8=s.regs.read 20
  · rw [show (s.regs.read 8 == s.regs.read 20)=true from beq_iff_eq.mpr h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
    change s.pc+4#64+44#64=_
    rw [hp]; decide
  · rw [show (s.regs.read 8 == s.regs.read 20)=false from Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e)),ite_eq_right h]
    refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
    change s.pc+4#64+4#64=_
    rw [hp]; decide

theorem x_scalar_padding (s : Arm64.State) (hp : s.pc=0x1028a90) :
    let t := execWords callerXScalarPadWords s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧ t.pc=0x1028aa0 := by
  refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
  change s.pc+4#64+4#64+4#64+4#64=_
  rw [hp]; decide

#print axioms x_vector_tail_dispatch
#print axioms x_scalar_padding

end StereoApprox.Canonical
