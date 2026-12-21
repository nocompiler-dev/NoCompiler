import CanonicalCallerX
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def XCode (s : Arm64.State) : Prop :=
  ∀ j : Fin 6, s.mem.read32 (0x1028aa0#64+BitVec.ofNat 64 (4*j.val)) =
    callerXScalarWords[j.val]'(by simpa [callerXScalarWords] using j.isLt) ∧
    s.mem.canExec (0x1028aa0#64+BitVec.ofNat 64 (4*j.val)) 4=true

theorem x_code_after_store (s : Arm64.State) (v : BitVec 32)
    (hc : XCode s)
    (hs : ∀ j : Fin 6, ∀ i < 4, 4 ≤
      (0x1028aa0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-xOut s).toNat) :
    XCode (s.setMem (s.mem.write32 (xOut s) v)) := by
  intro j
  have H := hc j
  change (s.mem.write32 (xOut s) v).read32 _ = _ ∧
    (s.mem.write32 (xOut s) v).canExec _ 4=true
  refine ⟨?_,?_⟩
  · rw [← H.1]
    apply read32_preserved
    intro i hi
    exact w_other_byte _ _ _ _ (hs j i hi)
  · rw [Adequacy.canExec_congr]
    · exact H.2
    · intro p
      have H := Adequacy.perm_writeSized s.mem .W32 (xOut s) (v.zeroExtend 64) p
      simpa only [Memory.writeSized,show (v.zeroExtend 64).truncate 32=v by simp] using H

#print axioms x_code_after_store

theorem x_iteration_fetch (s : Arm64.State) (width : Fin 2593) (x : Fin 2592)
    (pc : s.pc=0x1028aa0) (hr : s.status=.Running) (code : XCode s)
    (hx : (s.regs.read 8).truncate 32=BitVec.ofNat 32 x.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hp : s.mem.canWrite (xOut s) 4=true)
    (sep : ∀ j : Fin 6, ∀ i < 4, 4 ≤
      (0x1028aa0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-xOut s).toNat) :
    FetchTrace callerXScalarWords s := by
  apply fetch_trace_of_prefixes
  intro j
  let a := execWords (callerXScalarWords.take 3) s
  have A := caller_x_scalar_stored s width x hx hc hp
  have C : XCode a := by
    intro k
    have H := x_code_after_store s (axis32 width.val x.val) code sep k
    change a.mem.read32 _ = _ ∧ a.mem.canExec _ 4=true
    rw [A.1]
    exact H
  let t := execWords (callerXScalarWords.take j.val) s
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by
    have := j.isLt
    change j.val<6 at this
    omega
  have D : ∀ k : Fin 6, (Arm64.decode (callerXScalarWords[k.val]'(by simp [callerXScalarWords]))).isSome=true := by decide
  have H := D ⟨j.val,j.isLt⟩
  have P : t.pc=0x1028aa0#64+BitVec.ofNat 64 (4*j.val) := by
    rcases J with h|h|h|h|h|h <;> unfold t <;> rw [h]
    · change s.pc=_; rw [pc]; decide
    · change s.pc+4#64=_; rw [pc]; decide
    · change s.pc+4#64+4#64=_; rw [pc]; decide
    · rw [A.2.2.1,pc]; decide
    · change a.pc+4#64=_; unfold a; rw [A.2.2.1,pc]; decide
    · change a.pc+4#64+4#64=_; unfold a; rw [A.2.2.1,pc]; decide
  have S : t.status=.Running := by
    rcases J with h|h|h|h|h|h <;> unfold t <;> rw [h]
    · exact hr
    · exact hr
    · exact hr
    · exact A.2.1.trans hr
    · exact A.2.1.trans hr
    · exact A.2.1.trans hr
  have M : XCode t := by
    rcases J with h|h|h|h|h|h <;> unfold t <;> rw [h]
    · exact code
    · exact code
    · exact code
    · exact C
    · exact C
    · exact C
  have F := M ⟨j.val,j.isLt⟩
  cases hd : Arm64.decode callerXScalarWords[j.val] with
  | none => simp [hd] at H
  | some i =>
    refine ⟨⟨i,rfl⟩,S,?_,?_,?_⟩
    · rw [P]
      have E : ∀ k : Fin 6, (0x1028aa0#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
      exact E ⟨j.val,j.isLt⟩
    · rw [P]; exact F.2
    · rw [P]; exact F.1

#print axioms x_iteration_fetch

def XCodeSeparated (n : Nat) (s : Arm64.State) : Prop :=
  ∀ k < n, ∀ j : Fin 6, ∀ i < 4,
    4 ≤ (0x1028aa0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (xOut s+BitVec.ofNat 64 (4*k))).toNat

private theorem x_offset_next (a b : BitVec 64) : a+((b+1#64)<<<2)=a+(b<<<2)+4#64 := by bv_decide

theorem x_loop_reach (width : Fin 2593) (start n : Nat) (s : Arm64.State)
    (h : XLoopHead width start (n+1) s)
    (hr : s.status=.Running) (code : XCode s) (sep : XCodeSeparated (n+1) s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN xStep (n+1) s) s := by
  induction n generalizing start s
  all_goals
    have hx : start<2592 := by have := h.endIndex; have := width.isLt; omega
    have W := h.writes 0 (by omega)
    simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at W
    have S : ∀ j : Fin 6, ∀ i < 4, 4 ≤
        (0x1028aa0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-xOut s).toNat := by
      intro j i hi
      simpa using sep 0 (by omega) j i hi
    have F := x_iteration_fetch s width ⟨start,hx⟩ h.pc hr code
      (by rw [h.index]; simp) h.center W S
    have H := fetched_trace callerXScalarWords s F
  · exact H
  · rename_i n ih
    let t := xStep s
    have I := caller_x_iteration s width ⟨start,hx⟩ h.pc h.index h.widthReg h.center W
    have N : xOut t=xOut s+4#64 := by
      unfold xOut
      change (execWords callerXScalarWords s).regs.read 19 +
        ((execWords callerXScalarWords s).regs.read 8 <<< 2)=_
      rw [I.2.2.1,I.2.1,h.index,BitVec.ofNat_add]
      exact x_offset_next _ _
    have J : start+1 ≠ width.val := by have := h.endIndex; omega
    have K : XLoopHead width (start+1) (n+1) t := by
      refine ⟨?_,I.2.1,I.2.2.2.1.trans h.widthReg,I.2.2.2.2.1.trans h.center,?_,?_⟩
      · change (execWords callerXScalarWords s).pc=_
        rw [I.2.2.2.2.2.2,ite_eq_right J]
      · have := h.endIndex; omega
      · intro j hj
        rw [N,show t.mem=s.mem.write32 (xOut s) (axis32 width.val start) from I.1]
        have P (mem : Memory) (a p : BitVec 64) (v : BitVec 32) :
            (mem.write32 a v).canWrite p 4 = mem.canWrite p 4 := by
          simpa only [Memory.writeSized,show (v.zeroExtend 64).truncate 32=v by simp] using
            NoCompiler.ISA.AArch64.Lowering.canWrite_after_store mem .W32 a (v.zeroExtend 64) p 4
        rw [P,show xOut s+4#64+BitVec.ofNat 64 (4*j)=xOut s+BitVec.ofNat 64 (4*(j+1)) by
          rw [Nat.mul_succ,BitVec.ofNat_add]; bv_omega]
        exact h.writes (j+1) (by omega)
    have C : XCode t := by
      intro j
      have C := x_code_after_store s (axis32 width.val start) code S j
      change t.mem.read32 _ = _ ∧ t.mem.canExec _ 4=true
      rw [show t.mem=s.mem.write32 (xOut s) (axis32 width.val start) from I.1]
      exact C
    have Sep : XCodeSeparated (n+1) t := by
      intro k hk j i hi
      rw [N,show xOut s+4#64+BitVec.ofNat 64 (4*k)=xOut s+BitVec.ofNat 64 (4*(k+1)) by
        rw [Nat.mul_succ,BitVec.ofNat_add]; bv_omega]
      exact sep (k+1) (by omega) j i hi
    apply Core.Reach.trans H
    intro u hu
    subst u
    exact ih (start+1) t K (I.2.2.2.2.2.1.trans hr) C Sep

#print axioms x_loop_reach

theorem x_loop_hardware_exact (width : Fin 2593) (start n : Nat) (s : Arm64.State)
    (h : XLoopHead width start (n+1) s)
    (hr : s.status=.Running) (code : XCode s) (sep : XCodeSeparated (n+1) s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => ExactPhase xOut 1 (n+1) (fun j => axis32 width.val (start+j)) s t ∧
        t.pc=0x1028ab8 ∧ t.regs.read 8=BitVec.ofNat 64 width.val ∧ t.status=.Running) s := by
  apply Core.Reach.mono _ (x_loop_reach width start n s h hr code sep)
  intro t ht
  subst t
  have H := x_loop_exact width start n s h
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.trans hr⟩

#print axioms x_loop_hardware_exact

end StereoApprox.Canonical
