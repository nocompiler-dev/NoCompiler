import CanonicalCallerXVectorSetup
import CanonicalCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def xTailEntry (s : Arm64.State) :=
  execWords callerXScalarPadWords (execWords callerXVectorTailWords s)

private theorem x_tail_entry_cut (s a t : Arm64.State)
    (ha : a=execWords callerXVectorTailWords s)
    (ht : t=execWords callerXScalarPadWords a)
    (width : Fin 2593) (start n : Nat)
    (hp : s.pc=0x1028a88)
    (hx : s.regs.read 8=BitVec.ofNat 64 start)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hsize : start+(n+1)=width.val)
    (writes : ∀ j<n+1, s.mem.canWrite (xOut s+BitVec.ofNat 64 (4*j)) 4=true) :
    XLoopHead width start (n+1) t ∧ t.mem=s.mem ∧ xOut t=xOut s ∧ t.status=s.status := by
  have H : s.regs.read 8≠s.regs.read 20 := by
    rw [hx,hw]
    intro E
    have V := congrArg BitVec.toNat E
    have W := width.isLt
    simp [Nat.mod_eq_of_lt (show start<2^64 by omega),Nat.mod_eq_of_lt (show width.val<2^64 by omega)] at V
    omega
  have A : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧
      a.pc=0x1028a90 := by
    have R : a.regs=s.regs ∧ a.mem=s.mem ∧ a.status=s.status ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧
      a.pc=(if s.regs.read 8=s.regs.read 20 then 0x1028ab8 else 0x1028a90) := by
      rw [ha]; exact x_vector_tail_dispatch s hp
    rw [if_neg H] at R
    exact R
  have B : t.regs=a.regs ∧ t.mem=a.mem ∧ t.status=a.status ∧
      (∀ r : BitVec 5, t.readVReg128 r=a.readVReg128 r) ∧ t.pc=0x1028aa0 := by
    rw [ht]; exact x_scalar_padding a A.2.2.2.2
  have G := B.1.trans A.1
  have M := B.2.1.trans A.2.1
  have O : xOut t=xOut s := by unfold xOut; rw [G]
  refine ⟨⟨B.2.2.2.2,?_,?_,?_,hsize,?_⟩,M,O,B.2.2.1.trans A.2.2.1⟩
  · rw [G,hx]
  · rw [G,hw]
  · change (t.readVReg128 0).truncate 32=_
    rw [B.2.2.2.1 0,A.2.2.2.1 0]
    exact hc
  · intro j hj; rw [M,O]; exact writes j hj

theorem x_tail_entry (s : Arm64.State)
    (width : Fin 2593) (start n : Nat)
    (hp : s.pc=0x1028a88)
    (hx : s.regs.read 8=BitVec.ofNat 64 start)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hsize : start+(n+1)=width.val)
    (writes : ∀ j<n+1, s.mem.canWrite (xOut s+BitVec.ofNat 64 (4*j)) 4=true) :
    XLoopHead width start (n+1) (xTailEntry s) ∧
    (xTailEntry s).mem=s.mem ∧ xOut (xTailEntry s)=xOut s ∧ (xTailEntry s).status=s.status :=
  x_tail_entry_cut s (execWords callerXVectorTailWords s) (xTailEntry s) rfl rfl width start n hp hx hw hc hsize writes

#print axioms x_tail_entry

private theorem x_join_cut (width : Fin 2593) (g n : Nat) (a b : Arm64.State)
    (size : 8*(g+1)+(n+1)=width.val)
    (V : ExactPhase xVectorOut 8 (g+1) (fun j => axis32 width.val j) a b)
    (pc : b.pc=0x1028a88) (status : b.status=a.status)
    (regs : ∀ r : BitVec 5, r≠10 → r≠9 → b.regs.read r=a.regs.read r)
    (simd : ∀ r : BitVec 5, r≠2 → r≠5 → r≠6 → b.readVReg128 r=a.readVReg128 r)
    (perm : ∀ p bytes, b.mem.canWrite p bytes=a.mem.canWrite p bytes)
    (base : xVectorOut a=a.regs.read 19)
    (index : a.regs.read 8=BitVec.ofNat 64 (8*(g+1)))
    (hw : a.regs.read 20=BitVec.ofNat 64 width.val)
    (center : a.readVReg32 0=center32 width.val)
    (writes : ∀ j<width.val, a.mem.canWrite (xVectorOut a+BitVec.ofNat 64 (4*j)) 4=true) :
    let c := xTailEntry b
    let t := runN xStep (n+1) c
    (∀ j<width.val, t.mem.read32 (xVectorOut a+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-xVectorOut a).toNat → t.mem.read8 p=a.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=a.status := by
  have X : b.regs.read 8=BitVec.ofNat 64 (8*(g+1)) := (regs 8 (by decide) (by decide)).trans index
  have W : b.regs.read 20=BitVec.ofNat 64 width.val := (regs 20 (by decide) (by decide)).trans hw
  have C : b.readVReg32 0=center32 width.val := by
    change (b.readVReg128 0).truncate 32=_
    rw [simd 0 (by decide) (by decide) (by decide)]
    exact center
  have O : xOut b=xVectorOut a+BitVec.ofNat 64 (4*8*(g+1)) := by
    unfold xOut
    rw [regs 19 (by decide) (by decide),X,base]
    have H (k : Nat) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4*k) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq, Nat.mul_comm,Nat.mul_mod_mod]
    rw [H,Nat.mul_assoc]
  have WP : ∀ j<n+1, b.mem.canWrite (xOut b+BitVec.ofNat 64 (4*j)) 4=true := by
    intro j hj
    rw [perm,O,add_offsets,show 4*8*(g+1)+4*j=4*(8*(g+1)+j) by omega]
    exact writes _ (by omega)
  have T := x_tail_entry b width (8*(g+1)) n pc X W C size WP
  let c := xTailEntry b
  let t := runN xStep (n+1) c
  have S := x_loop_exact width (8*(g+1)) n c T.1
  have J := exact_phase_join xVectorOut xOut 8 1 (g+1) (n+1) (axis32 width.val) a b c t
    V S.1 T.2.1 (T.2.2.1.trans O) (by have := width.isLt; omega)
  exact ⟨fun j hj => J.1 j (by omega),fun p hp => J.2 p (by omega),S.2.1,
    S.2.2.2.trans (T.2.2.2.trans status)⟩

theorem x_vector_scalar_exact (width : Fin 2593) (g n : Nat) (s : Arm64.State)
    (h : XVectorHead width.val 0 (g+1) s)
    (size : 8*(g+1)+(n+1)=width.val)
    (base : xVectorOut s=s.regs.read 19)
    (index : s.regs.read 8=BitVec.ofNat 64 (8*(g+1)))
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (center : s.readVReg32 0=center32 width.val)
    (writes : ∀ j<width.val, s.mem.canWrite (xVectorOut s+BitVec.ofNat 64 (4*j)) 4=true) :
    let b := runN xVectorStep (g+1) s
    let t := runN xStep (n+1) (xTailEntry b)
    (∀ j<width.val, t.mem.read32 (xVectorOut s+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-xVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  have V := x_vector_loop_exact width.val 0 g s h
  have E : ExactPhase xVectorOut 8 (g+1) (axis32 width.val) s (runN xVectorStep (g+1) s) := by
    simpa only [Nat.zero_add] using V.1
  exact x_join_cut width g n s _ size E V.2.1 V.2.2.2.1 V.2.2.2.2.1 V.2.2.2.2.2.1
    V.2.2.2.2.2.2 base index hw center writes

#print axioms x_vector_scalar_exact

private theorem x_vector_only_cut (width : Fin 2593) (g : Nat) (s b : Arm64.State)
    (size : 8*(g+1)=width.val)
    (V : ExactPhase xVectorOut 8 (g+1) (axis32 width.val) s b)
    (pc : b.pc=0x1028a88) (equal : b.regs.read 8=b.regs.read 20)
    (status : b.status=s.status) :
    let t := execWords callerXVectorTailWords b
    (∀ j<width.val, t.mem.read32 (xVectorOut s+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-xVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  have A := x_vector_tail_dispatch b pc
  dsimp only at A
  rw [ite_eq_left equal] at A
  refine ⟨?_,?_,A.2.2.2.2,A.2.2.1.trans status⟩
  · intro j hj
    rw [A.2.1]
    exact V.outputs j (by omega)
  · intro p hp
    rw [A.2.1]
    exact V.other p (by omega)

theorem x_vector_only_exact (width : Fin 2593) (g : Nat) (s : Arm64.State)
    (h : XVectorHead width.val 0 (g+1) s)
    (size : 8*(g+1)=width.val)
    (index : s.regs.read 8=BitVec.ofNat 64 width.val)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val) :
    let b := runN xVectorStep (g+1) s
    let t := execWords callerXVectorTailWords b
    (∀ j<width.val, t.mem.read32 (xVectorOut s+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ p, 4*width.val≤(p-xVectorOut s).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028ab8 ∧ t.status=s.status := by
  have V := x_vector_loop_exact width.val 0 g s h
  have E : ExactPhase xVectorOut 8 (g+1) (axis32 width.val) s (runN xVectorStep (g+1) s) := by
    simpa only [Nat.zero_add] using V.1
  have X : (runN xVectorStep (g+1) s).regs.read 8=(runN xVectorStep (g+1) s).regs.read 20 := by
    rw [V.2.2.2.2.1 8 (by decide) (by decide),V.2.2.2.2.1 20 (by decide) (by decide),index,hw]
  exact x_vector_only_cut width g s _ size E V.2.1 X V.2.2.2.1

#print axioms x_vector_only_exact

end StereoApprox.Canonical
