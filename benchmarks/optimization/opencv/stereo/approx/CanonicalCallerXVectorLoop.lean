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

structure XVectorHead (width start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x1028a60
  count : s.regs.read 10=BitVec.ofNat 64 (8*n)
  bound : start+8*n≤width
  widthBound : width≤2592
  indices : ∀ i<4, lane32 (s.readVReg128 2) i=BitVec.ofNat 32 (start+i)
  four : ∀ i<4, lane32 (s.readVReg128 3) i=4#32
  eight : ∀ i<4, lane32 (s.readVReg128 4) i=8#32
  center : ∀ i<4, lane32 (s.readVReg128 1) i=center32 width
  writes : ∀ j<2*n, s.mem.canWrite (xVectorOut s+BitVec.ofNat 64 (16*j)) 16=true

private theorem x_write128_perm (m : Memory) (a : BitVec 64) (v : BitVec 128) (p : BitVec 64) (bytes : Nat) :
    (m.write128 a v).canWrite p bytes=m.canWrite p bytes := by
  unfold Memory.write128
  have H (m : Memory) (a : BitVec 64) (v : BitVec 64) :
      (m.write64 a v).canWrite p bytes=m.canWrite p bytes :=
    NoCompiler.ISA.AArch64.Lowering.canWrite_after_store m .X64 a v p bytes
  rw [H,H]

private theorem x_vector_count_next (n : Nat) (hn : 8*(n+1)<2^64) :
    BitVec.ofNat 64 (8*(n+1))-8#64=BitVec.ofNat 64 (8*n) := by
  rw [Nat.mul_succ,BitVec.ofNat_add]
  bv_omega

theorem x_vector_loop_trace (width start n : Nat) (s : Arm64.State)
    (h : XVectorHead width start (n+1) s) :
    ExactTrace xVectorStep xVectorOut 8 (n+1) (fun j => axis32 width (start+j)) s ∧
    (runN xVectorStep (n+1) s).pc=0x1028a88 ∧
    (runN xVectorStep (n+1) s).regs.read 10=0 ∧
    (runN xVectorStep (n+1) s).status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠9 → (runN xVectorStep (n+1) s).regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠2 → r≠5 → r≠6 → (runN xVectorStep (n+1) s).readVReg128 r=s.readVReg128 r) ∧
    (∀ p bytes, (runN xVectorStep (n+1) s).mem.canWrite p bytes=s.mem.canWrite p bytes) := by
  induction n generalizing start s
  case' zero => let m : Nat := 0
  case' succ n ih => let m : Nat := n+1
  all_goals
    have Bound := h.bound
    have Width := h.widthBound
    have W0 := h.writes 0 (by omega)
    have W1 := h.writes 1 (by omega)
    simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at W0
    have E : xVectorOut s+BitVec.ofNat 64 (16*1)=s.regs.read 9 := by unfold xVectorOut; bv_omega
    rw [E] at W1
    have I := x_vector_iteration s width start h.pc h.indices h.four h.center W0 W1
    let t := xVectorStep s
    have F : ExactStep xVectorOut 8 (fun j => axis32 width (start+j)) s t := I.1
    have Perm : ∀ p bytes, t.mem.canWrite p bytes=s.mem.canWrite p bytes := by
      intro p bytes
      rw [I.2.2.2.2.2.2.2,x_write128_perm,x_write128_perm]
    have C : t.regs.read 10=BitVec.ofNat 64 (8*m) := by
      rw [I.2.1,h.count]
      exact x_vector_count_next m (by omega)
    have P : t.pc=(if m=0 then 0x1028a88 else 0x1028a60) := by
      change (xVectorStep s).pc=_
      rw [I.2.2.2.2.2.2.1,h.count]
      have J : BitVec.ofNat 64 (8*(m+1))=8#64 ↔ m=0 := by
        constructor
        · intro he
          have H := congrArg BitVec.toNat he
          simp [Nat.mod_eq_of_lt (show 8*(m+1)<2^64 by omega)] at H
          omega
        · intro he; rw [he]; try decide
      change (if BitVec.ofNat 64 (8*(m+1))=8#64 then 0x1028a88 else 0x1028a60)=_
      by_cases z : m=0
      · rw [if_pos (J.mpr z),if_pos z]
      · rw [if_neg (fun e => z (J.mp e)),if_neg z]
  case zero =>
    rw [if_pos (show m=0 by rfl)] at P
    exact ⟨⟨F,trivial⟩,P,C,I.2.2.1,I.2.2.2.1,I.2.2.2.2.1,Perm⟩
  case succ =>
    rw [if_neg (show m≠0 by omega)] at P
    have K : XVectorHead width (start+8) (n+1) t := by
      refine ⟨P,C,by omega,Width,?_,?_,?_,?_,?_⟩
      · intro i hi
        rw [I.2.2.2.2.2.1 i hi,h.indices i hi,h.eight i hi]
        rw [show start+8+i=start+i+8 by omega,show (8#32)=BitVec.ofNat 32 8 by rfl,← BitVec.ofNat_add]
      · intro i hi
        rw [I.2.2.2.2.1 3 (by decide) (by decide) (by decide)]
        exact h.four i hi
      · intro i hi
        rw [I.2.2.2.2.1 4 (by decide) (by decide) (by decide)]
        exact h.eight i hi
      · intro i hi
        rw [I.2.2.2.2.1 1 (by decide) (by decide) (by decide)]
        exact h.center i hi
      · intro j hj
        rw [F.next,I.2.2.2.2.2.2.2,x_write128_perm,x_write128_perm]
        have E : xVectorOut s+BitVec.ofNat 64 (4*8)+BitVec.ofNat 64 (16*j)=
            xVectorOut s+BitVec.ofNat 64 (16*(j+2)) := by rw [Nat.mul_add,BitVec.ofNat_add]; bv_omega
        rw [E]
        exact h.writes (j+2) (by omega)
    have R := ih (start+8) t K
    refine ⟨⟨F,?_⟩,R.2.1,R.2.2.1,R.2.2.2.1.trans I.2.2.1,?_,?_,?_⟩
    · have E : (fun j => axis32 width (start+8+j))=(fun j => axis32 width (start+(j+8))) := by
        funext j; congr 1; omega
      rw [← E]
      exact R.1
    · intro r h10 h9
      exact (R.2.2.2.2.1 r h10 h9).trans (I.2.2.2.1 r h10 h9)
    · intro r h2 h5 h6
      exact (R.2.2.2.2.2.1 r h2 h5 h6).trans (I.2.2.2.2.1 r h2 h5 h6)
    · intro p bytes
      exact (R.2.2.2.2.2.2 p bytes).trans (Perm p bytes)
theorem x_vector_loop_exact (width start n : Nat) (s : Arm64.State)
    (h : XVectorHead width start (n+1) s) :
    ExactPhase xVectorOut 8 (n+1) (fun j => axis32 width (start+j)) s
      (runN xVectorStep (n+1) s) ∧
    (runN xVectorStep (n+1) s).pc=0x1028a88 ∧
    (runN xVectorStep (n+1) s).regs.read 10=0 ∧
    (runN xVectorStep (n+1) s).status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠9 → (runN xVectorStep (n+1) s).regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠2 → r≠5 → r≠6 → (runN xVectorStep (n+1) s).readVReg128 r=s.readVReg128 r) ∧
    (∀ p bytes, (runN xVectorStep (n+1) s).mem.canWrite p bytes=s.mem.canWrite p bytes) := by
  have T := x_vector_loop_trace width start n s h
  have B : 4*8*(n+1)<2^64 := by have := h.bound; have := h.widthBound; omega
  exact ⟨exact_phase xVectorStep xVectorOut 8 (n+1) _ s B T.1,T.2⟩

#print axioms x_vector_loop_exact

end StereoApprox.Canonical
