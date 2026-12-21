import CanonicalCallerELF
import CanonicalAxis
import RowBody
import CanonicalCallerWLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem caller_x_center_exact : ∀ width : Fin 2593,
    evalFixedToFp32_32 true 1 (BitVec.ofNat 32 width.val)=center32 width.val := by native_decide

theorem caller_x_center (s : Arm64.State) (width : Fin 2593)
    (h : (s.regs.read 20).truncate 32=BitVec.ofNat 32 width.val) :
    (execWords callerXAxisCenterWords s).readVReg32 0=center32 width.val := by
  change ((evalFixedToFp32_32 true 1 ((s.regs.read 20).truncate 32)).zeroExtend 128).truncate 32=_
  rw [h]
  simpa using caller_x_center_exact width

theorem caller_x_scalar_arithmetic (s : Arm64.State) (width : Fin 2593) (x : Fin 2592)
    (hx : (s.regs.read 8).truncate 32=BitVec.ofNat 32 x.val)
    (hc : s.readVReg32 0=center32 width.val) :
    (execWords (callerXScalarWords.take 2) s).readVReg32 1=axis32 width.val x.val := by
  change ((fpSub32 ((evalIntToFp32_32 true ((s.regs.read 8).truncate 32)).zeroExtend 128 |>.truncate 32)
    (s.readVReg32 0)).zeroExtend 128).truncate 32=_
  rw [hx,hc]
  simp [axis32]

#print axioms caller_x_center
#print axioms caller_x_scalar_arithmetic
def xOut (s : Arm64.State) := s.regs.read 19+(s.regs.read 8 <<< 2)

private theorem caller_x_store (s : Arm64.State)
    (hp : s.mem.canWrite (xOut s) 4=true) :
    execWords [0xbc287a61] s=(s.setMem (s.mem.write32 (xOut s) (s.readVReg32 1))).advancePC := by
  change (if !(s.mem.canWrite (xOut s) 4) then _ else _) = _
  rw [hp]
  rfl

theorem caller_x_scalar_stored (s : Arm64.State) (width : Fin 2593) (x : Fin 2592)
    (hx : (s.regs.read 8).truncate 32=BitVec.ofNat 32 x.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hp : s.mem.canWrite (xOut s) 4=true) :
    let t := execWords (callerXScalarWords.take 3) s
    t.mem=s.mem.write32 (xOut s) (axis32 width.val x.val) ∧
    t.status=s.status ∧ t.pc=s.pc+12#64 ∧
    t.regs=s.regs ∧ t.readVReg32 0=s.readVReg32 0 := by
  let a := execWords (callerXScalarWords.take 2) s
  have V := caller_x_scalar_arithmetic s width x hx hc
  have M : a.mem=s.mem := rfl
  have O : xOut a=xOut s := rfl
  have P : a.mem.canWrite (xOut a) 4=true := by rw [M,O]; exact hp
  have E : execWords (callerXScalarWords.take 3) s=execWords [0xbc287a61] a := by
    unfold a
    rw [show callerXScalarWords.take 3=(callerXScalarWords.take 2)++[0xbc287a61] by decide]
    unfold execWords
    rw [List.foldl_append]
  dsimp only
  rw [E,caller_x_store a P]
  refine ⟨?_,rfl,?_,rfl,rfl⟩
  · change a.mem.write32 (xOut a) (a.readVReg32 1)=_
    rw [M,O,V]
  · change s.pc+4#64+4#64+4#64=_
    bv_omega

#print axioms caller_x_scalar_stored

theorem caller_x_advance (s : Arm64.State) (hp : s.pc=0x1028aac) :
    let t := execWords (callerXScalarWords.drop 3) s
    t.regs.read 8=s.regs.read 8+1#64 ∧
    t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    t.pc=(if s.regs.read 20=s.regs.read 8+1#64 then 0x1028ab8 else 0x1028aa0) := by
  let a := (s.writeReg64 (.gpr 8) (s.regs.read 8+1#64)).advancePC
  have A : execWords [0x91000508] s=a := by
    change (s.writeReg64 (.gpr 8) (AddWithCarry64 (s.regs.read 8) 1#64 false).1).advancePC=_
    have H (v : BitVec 64) : (AddWithCarry64 v 1#64 false).1=v+1#64 := by
      change ((0#65+((1#64).zeroExtend 65+v.zeroExtend 65)).truncate 64)=_
      bv_decide
    rw [H]
  let b := (a.setPState (AddWithCarry64 (a.regs.read 20) (~~~a.regs.read 8) true).2).advancePC
  have B : execWords [0xeb08029f] a=b := by
    change (a.setPState (AddWithCarry64 (a.regs.read 20) (~~~(a.regs.read 8 <<< 0)) true).2).advancePC=_
    rw [BitVec.shiftLeft_zero]
  have C : execWords [0x54ffff61] b=if !b.pstate.z then b.setPC (b.pc+(-20#64)) else b.advancePC := rfl
  have Z : b.pstate.z=(s.regs.read 20 == s.regs.read 8+1#64) := cmp64_zero _ _
  dsimp only
  rw [show callerXScalarWords.drop 3=[0x91000508,0xeb08029f,0x54ffff61] by decide,exec_cons,A,exec_cons,B,C,Z]
  by_cases h : s.regs.read 20=s.regs.read 8+1#64
  · rw [show (s.regs.read 20 == s.regs.read 8+1#64)=true from beq_iff_eq.mpr h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    change s.pc+4#64+4#64+4#64=_
    rw [hp]; decide
  · rw [show (s.regs.read 20 == s.regs.read 8+1#64)=false from Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e)),ite_eq_right h]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    change s.pc+4#64+4#64+(-20#64)=_
    rw [hp]; decide

#print axioms caller_x_advance

theorem caller_x_iteration (s : Arm64.State) (width : Fin 2593) (x : Fin 2592)
    (pc : s.pc=0x1028aa0)
    (hx : s.regs.read 8=BitVec.ofNat 64 x.val)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hp : s.mem.canWrite (xOut s) 4=true) :
    let t := execWords callerXScalarWords s
    t.mem=s.mem.write32 (xOut s) (axis32 width.val x.val) ∧
    t.regs.read 8=BitVec.ofNat 64 (x.val+1) ∧
    t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.status=s.status ∧
    t.pc=(if x.val+1=width.val then 0x1028ab8 else 0x1028aa0) := by
  let a := execWords (callerXScalarWords.take 3) s
  have H := caller_x_scalar_stored s width x (by rw [hx]; simp) hc hp
  have P : a.pc=0x1028aac := by
    change (execWords (callerXScalarWords.take 3) s).pc=_
    rw [H.2.2.1,pc]; decide
  have A := caller_x_advance a P
  have E : execWords callerXScalarWords s=execWords (callerXScalarWords.drop 3) a := by
    unfold a execWords
    rw [← List.foldl_append,List.take_append_drop]
  dsimp only
  rw [E]
  refine ⟨A.2.2.2.2.1.trans H.1,?_,?_,?_,A.2.2.2.1.trans H.2.2.2.2,A.2.2.2.2.2.1.trans H.2.1,?_⟩
  · rw [A.1,congrArg (fun r => r.read 8) H.2.2.2.1,hx,BitVec.ofNat_add]
  · exact A.2.1.trans (congrArg (fun r => r.read 19) H.2.2.2.1)
  · exact A.2.2.1.trans (congrArg (fun r => r.read 20) H.2.2.2.1)
  · rw [A.2.2.2.2.2.2,congrArg (fun r => r.read 20) H.2.2.2.1,
      congrArg (fun r => r.read 8) H.2.2.2.1,hx,hw,← BitVec.ofNat_add]
    have E : BitVec.ofNat 64 width.val=BitVec.ofNat 64 (x.val+1) ↔ x.val+1=width.val := by
      constructor
      · intro e
        have H := congrArg BitVec.toNat e
        simp [Nat.mod_eq_of_lt (show width.val<2^64 by omega),Nat.mod_eq_of_lt (show x.val+1<2^64 by omega)] at H
        omega
      · intro e; rw [e]
    simp only [E]

#print axioms caller_x_iteration

def xStep := execWords callerXScalarWords

structure XLoopHead (width : Fin 2593) (start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x1028aa0
  index : s.regs.read 8=BitVec.ofNat 64 start
  widthReg : s.regs.read 20=BitVec.ofNat 64 width.val
  center : s.readVReg32 0=center32 width.val
  endIndex : start+n=width.val
  writes : ∀ j<n, s.mem.canWrite (xOut s+BitVec.ofNat 64 (4*j)) 4=true

theorem x_loop_trace (width : Fin 2593) (start n : Nat) (s : Arm64.State)
    (h : XLoopHead width start (n+1) s) :
    ExactTrace xStep xOut 1 (n+1) (fun j => axis32 width.val (start+j)) s ∧
    (runN xStep (n+1) s).pc=0x1028ab8 ∧
    (runN xStep (n+1) s).regs.read 8=BitVec.ofNat 64 width.val ∧
    (runN xStep (n+1) s).status=s.status := by
  induction n generalizing start s
  all_goals
    have hx : start<2592 := by have := h.endIndex; have := width.isLt; omega
    have W := h.writes 0 (by omega)
    simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at W
    have I := caller_x_iteration s width ⟨start,hx⟩ h.pc h.index h.widthReg h.center W
    let t := xStep s
    have N : xOut t=xOut s+4#64 := by
      unfold xOut
      change (execWords callerXScalarWords s).regs.read 19 +
        ((execWords callerXScalarWords s).regs.read 8 <<< 2)=_
      rw [I.2.2.1,I.2.1,h.index,BitVec.ofNat_add]
      have A (a b : BitVec 64) : a+((b+1#64)<<<2)=a+(b<<<2)+4#64 := by bv_decide
      exact A _ _
    have M : t.mem=s.mem.write32 (xOut s) (axis32 width.val start) := I.1
    have F : ExactStep xOut 1 (fun j => axis32 width.val (start+j)) s t := by
      refine ⟨N,?_,?_⟩
      · intro p hp
        rw [M]
        exact w_other_byte _ _ _ _ hp
      · intro j hj
        have E : j=0 := by omega
        subst j
        rw [M]
        simp only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
        exact w_read_after_write _ _ _
  · have J : start+1=width.val := h.endIndex
    have P : t.pc=0x1028ab8 := by
      change (execWords callerXScalarWords s).pc=_
      rw [I.2.2.2.2.2.2,ite_eq_left J]
    exact ⟨⟨F,trivial⟩,P,I.2.1.trans (congrArg (BitVec.ofNat 64) J),I.2.2.2.2.2.1⟩
  · rename_i n ih
    have J : start+1 ≠ width.val := by have := h.endIndex; omega
    have K : XLoopHead width (start+1) (n+1) t := by
      refine ⟨?_,I.2.1,I.2.2.2.1.trans h.widthReg,I.2.2.2.2.1.trans h.center,?_,?_⟩
      · change (execWords callerXScalarWords s).pc=_
        rw [I.2.2.2.2.2.2,ite_eq_right J]
      · have := h.endIndex; omega
      · intro j hj
        rw [N,M]
        have H (mem : Memory) (a p : BitVec 64) (v : BitVec 32) :
            (mem.write32 a v).canWrite p 4 = mem.canWrite p 4 := by
          simpa only [Memory.writeSized,show (v.zeroExtend 64).truncate 32=v by simp] using
            NoCompiler.ISA.AArch64.Lowering.canWrite_after_store mem .W32 a (v.zeroExtend 64) p 4
        rw [H,show xOut s+4#64+BitVec.ofNat 64 (4*j)=xOut s+BitVec.ofNat 64 (4*(j+1)) by
          rw [Nat.mul_succ,BitVec.ofNat_add]; bv_omega]
        exact h.writes (j+1) (by omega)
    have R := ih (start+1) t K
    refine ⟨⟨F,?_⟩,R.2.1,R.2.2.1,R.2.2.2.trans I.2.2.2.2.2.1⟩
    have E : (fun j => axis32 width.val (start+1+j)) =
        (fun j => axis32 width.val (start+(j+1))) := by
      funext j
      congr 1
      omega
    rw [← E]
    exact R.1

theorem x_loop_exact (width : Fin 2593) (start n : Nat) (s : Arm64.State)
    (h : XLoopHead width start (n+1) s) :
    ExactPhase xOut 1 (n+1) (fun j => axis32 width.val (start+j)) s
      (runN xStep (n+1) s) ∧
    (runN xStep (n+1) s).pc=0x1028ab8 ∧
    (runN xStep (n+1) s).regs.read 8=BitVec.ofNat 64 width.val ∧
    (runN xStep (n+1) s).status=s.status := by
  have T := x_loop_trace width start n s h
  have B : 4*1*(n+1)<2^64 := by
    have := h.endIndex
    have := width.isLt
    omega
  exact ⟨exact_phase xStep xOut 1 (n+1) _ s B T.1,T.2⟩

#print axioms x_loop_exact

end StereoApprox.Canonical
