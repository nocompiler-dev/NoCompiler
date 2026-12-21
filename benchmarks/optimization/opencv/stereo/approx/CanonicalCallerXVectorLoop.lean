import CanonicalCallerXVectorControl

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def xVectorStep := execWords callerXVectorWords

private theorem x_vector_iteration_cut (s a b t : Arm64.State)
    (ha : a=execWords (callerXVectorWords.take 5) s)
    (hb : b=execWords [0xad3f9925] a)
    (ht : t=execWords (callerXVectorWords.drop 6) b)
    (width start : Nat) (pc : s.pc=0x1028a60)
    (indices : ∀ i<4, lane32 (s.readVReg128 2) i=BitVec.ofNat 32 (start+i))
    (four : ∀ i<4, lane32 (s.readVReg128 3) i=4#32)
    (center : ∀ i<4, lane32 (s.readVReg128 1) i=center32 width)
    (h0 : s.mem.canWrite (xVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 9) 16=true) :
    ExactStep xVectorOut 8 (fun j => axis32 width (start+j)) s t ∧
    t.regs.read 10=s.regs.read 10-8#64 ∧
    t.status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠2 → r≠5 → r≠6 → t.readVReg128 r=s.readVReg128 r) ∧
    (∀ i<4, lane32 (t.readVReg128 2) i =
      lane32 (s.readVReg128 2) i+lane32 (s.readVReg128 4) i) ∧
    t.pc=(if s.regs.read 10=8 then 0x1028a88 else 0x1028a60) ∧
    t.mem=(s.mem.write128 (xVectorOut s) (a.readVReg128 5)).write128
      (s.regs.read 9) (a.readVReg128 6) := by
  have A : a.mem=s.mem ∧ a.status=s.status ∧ a.regs=s.regs ∧ a.pc=s.pc+20#64 ∧
      (∀ r : BitVec 5, r≠5 → r≠6 → a.readVReg128 r=s.readVReg128 r) := by
    rw [ha]; exact x_vector_prefix_frame s
  have O : xVectorOut a=xVectorOut s := by unfold xVectorOut; rw [A.2.2.1]
  have H0 : a.mem.canWrite (xVectorOut a) 16=true := by rw [A.1,O]; exact h0
  have H1 : a.mem.canWrite (a.regs.read 9) 16=true := by rw [A.1,A.2.2.1]; exact h1
  have B : b.status=a.status ∧ b.regs=a.regs ∧ b.pc=a.pc+4#64 ∧
      (∀ r : BitVec 5, b.readVReg128 r=a.readVReg128 r) := by
    rw [hb]; exact x_vector_store_frame a H0 H1
  have P : b.pc=0x1028a78 := by rw [B.2.2.1,A.2.2.2.1,pc]; decide
  have R := x_vector_advance b P
  have T : t.regs.read 10=b.regs.read 10-8#64 ∧ t.regs.read 9=b.regs.read 9+32#64 ∧
      t.mem=b.mem ∧ t.status=b.status ∧
      (∀ r : BitVec 5, r≠10 → r≠9 → t.regs.read r=b.regs.read r) ∧
      (∀ r : BitVec 5, r≠2 → t.readVReg128 r=b.readVReg128 r) ∧
      (∀ i<4, lane32 (t.readVReg128 2) i=lane32 (b.readVReg128 2) i+lane32 (b.readVReg128 4) i) ∧
      t.pc=(if b.regs.read 10=8 then 0x1028a88 else 0x1028a60) := by rw [ht]; exact R
  have G : b.regs=s.regs := B.2.1.trans A.2.2.1
  have V (i : Nat) (hi : i<4) : lane32 (a.readVReg128 5) i=axis32 width (start+i) ∧
      lane32 (a.readVReg128 6) i=axis32 width (start+i+4) := by
    rw [ha]; exact x_vector_arithmetic s width start indices four center i hi
  have L (i : Nat) (hi : i<4) :
      b.mem.read32 (xVectorOut a+BitVec.ofNat 64 (4*i))=lane32 (a.readVReg128 5) i ∧
      b.mem.read32 (a.regs.read 9+BitVec.ofNat 64 (4*i))=lane32 (a.readVReg128 6) i := by
    rw [hb]; exact x_vector_store_lanes a H0 H1 i hi
  refine ⟨⟨?_,?_,?_⟩,?_,T.2.2.2.1.trans (B.1.trans A.2.1),?_,?_,?_,?_,?_⟩
  · unfold xVectorOut
    rw [T.2.1,G]
    bv_omega
  · intro p hp
    rw [T.2.2.1,hb]
    exact (x_vector_store_other a H0 H1 p (by rw [O]; exact hp)).trans (congrArg (fun m => m.read8 p) A.1)
  · intro j hj
    rw [T.2.2.1]
    by_cases h : j<4
    · rw [← O]
      exact (L j h).1.trans (V j h).1
    · have h4 : j-4<4 := by omega
      have E : xVectorOut s+BitVec.ofNat 64 (4*j)=a.regs.read 9+BitVec.ofNat 64 (4*(j-4)) := by
        unfold xVectorOut
        rw [A.2.2.1,show 4*j=16+4*(j-4) by omega,BitVec.ofNat_add]
        bv_omega
      rw [E,(L (j-4) h4).2,(V (j-4) h4).2]
      congr 1; omega
  · rw [T.1,G]
  · intro r h10 h9
    rw [T.2.2.2.2.1 r h10 h9,G]
  · intro r h2 h5 h6
    rw [T.2.2.2.2.2.1 r h2,B.2.2.2 r,A.2.2.2.2 r h5 h6]
  · intro i hi
    rw [T.2.2.2.2.2.2.1 i hi,B.2.2.2 2,B.2.2.2 4,A.2.2.2.2 2 (by decide) (by decide),
      A.2.2.2.2 4 (by decide) (by decide)]
  · rw [T.2.2.2.2.2.2.2,G]
  · rw [T.2.2.1,hb,x_vector_store a H0 H1]
    change (a.mem.write128 (xVectorOut a) (a.readVReg128 5)).write128 (a.regs.read 9) (a.readVReg128 6)=_
    rw [A.1,O,A.2.2.1]

#print axioms x_vector_iteration_cut

theorem x_vector_iteration (s : Arm64.State)
    (width start : Nat) (pc : s.pc=0x1028a60)
    (indices : ∀ i<4, lane32 (s.readVReg128 2) i=BitVec.ofNat 32 (start+i))
    (four : ∀ i<4, lane32 (s.readVReg128 3) i=4#32)
    (center : ∀ i<4, lane32 (s.readVReg128 1) i=center32 width)
    (h0 : s.mem.canWrite (xVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 9) 16=true) :
    let a := execWords (callerXVectorWords.take 5) s
    let t := xVectorStep s
    ExactStep xVectorOut 8 (fun j => axis32 width (start+j)) s t ∧
    t.regs.read 10=s.regs.read 10-8#64 ∧
    t.status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠9 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠2 → r≠5 → r≠6 → t.readVReg128 r=s.readVReg128 r) ∧
    (∀ i<4, lane32 (t.readVReg128 2) i =
      lane32 (s.readVReg128 2) i+lane32 (s.readVReg128 4) i) ∧
    t.pc=(if s.regs.read 10=8 then 0x1028a88 else 0x1028a60) ∧
    t.mem=(s.mem.write128 (xVectorOut s) (a.readVReg128 5)).write128
      (s.regs.read 9) (a.readVReg128 6) := by
  let a := execWords (callerXVectorWords.take 5) s
  let b := execWords [0xad3f9925] a
  let t := execWords (callerXVectorWords.drop 6) b
  have R := x_vector_iteration_cut s a b t rfl rfl rfl width start pc indices four center h0 h1
  have E : xVectorStep s=t := by
    unfold xVectorStep t b a
    conv => lhs; rw [show callerXVectorWords=callerXVectorWords.take 5++[0xad3f9925]++callerXVectorWords.drop 6 by decide]
    simp only [execWords,List.foldl_append]
  dsimp only
  rw [E]
  exact R

#print axioms x_vector_iteration

end StereoApprox.Canonical
