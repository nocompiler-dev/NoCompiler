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

end StereoApprox.Canonical
