import CanonicalCallerWLoop
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Loaded scalar loop bytes. -/
def WCode (s : Arm64.State) : Prop :=
  ∀ j : Fin 12, s.mem.read32 (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)) =
    callerScalarGuardWords[j.val]'(by simpa [callerScalarGuardWords] using j.isLt) ∧
    s.mem.canExec (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)) 4=true

private theorem w_fetch_prefix (s : Arm64.State) (hp : s.mem.canRead (s.regs.read 11) 2=true) :
    let t := execWords (callerScalarGuardWords.take 1) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+4#64 ∧ t.regs.read 12=s.regs.read 12 := by
  rw [show callerScalarGuardWords.take 1 = [0x78c0256a] by decide]
  dsimp only
  rw [caller_w_load s hp]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms w_fetch_prefix
private theorem w_code_after_store (s : Arm64.State) (v : BitVec 32)
    (hc : WCode s)
    (hs : ∀ j : Fin 12, ∀ i < 4, 4 ≤
      (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 12).toNat) :
    WCode (s.setMem (s.mem.write32 (s.regs.read 12) v)) := by
  intro j
  have H := hc j
  change (s.mem.write32 (s.regs.read 12) v).read32 _ = _ ∧
    (s.mem.write32 (s.regs.read 12) v).canExec _ 4=true
  refine ⟨?_,?_⟩
  · rw [← H.1]
    apply read32_preserved
    intro i hi
    exact w_other_byte _ _ _ _ (hs j i hi)
  · rw [Adequacy.canExec_congr]
    · exact H.2
    · intro p
      have H := Adequacy.perm_writeSized s.mem .W32 (s.regs.read 12) (v.zeroExtend 64) p
      simpa only [Memory.writeSized,show (v.zeroExtend 64).truncate 32=v by simp] using H

#print axioms w_code_after_store

private theorem w_fetch_at (s t : Arm64.State) (j : Fin 12)
    (hc : WCode s) (hr : s.status=.Running)
    (hm : t.mem=s.mem) (hs : t.status=s.status)
    (hp : t.pc=0x1028ca0#64+BitVec.ofNat 64 (4*j.val)) :
    ∃ i, Arm64.decode (callerScalarGuardWords[j.val]'(by simp [callerScalarGuardWords]))=some i ∧
      t.status=.Running ∧ t.pc.toNat%4=0 ∧ t.mem.canExec t.pc 4=true ∧
      t.mem.read32 t.pc=callerScalarGuardWords[j.val]'(by simp [callerScalarGuardWords]) := by
  have D : ∀ j : Fin 12, (Arm64.decode (callerScalarGuardWords[j.val]'(by simp [callerScalarGuardWords]))).isSome=true := by decide
  have H := D j
  cases hd : Arm64.decode (callerScalarGuardWords[j.val]'(by simp [callerScalarGuardWords])) with
  | none => simp [hd] at H
  | some i =>
    refine ⟨i,rfl,hs.trans hr,?_,?_,?_⟩
    · rw [hp]
      have A : ∀ j : Fin 12, (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)).toNat%4=0 := by decide
      exact A j
    · rw [hm,hp]; exact (hc j).2
    · rw [hm,hp]; exact (hc j).1

#print axioms w_fetch_at

private theorem w_prefix_frame (s : Arm64.State) (j : Fin 9) :
    let t := execWords ((callerScalarGuardWords.drop 1).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) ∧
    t.regs.read 12=s.regs.read 12 := by
  have C : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 := by omega
  rcases C with h|h|h|h|h|h|h|h|h
  all_goals dsimp only; rw [h]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega,rfl⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega,rfl⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64=_; bv_omega,rfl⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64+4#64=_; bv_omega,rfl⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_; bv_omega,rfl⟩
  · let a := execWords callerWPrefixWords s
    have E : execWords ((callerScalarGuardWords.drop 1).take 7) s = execWords [0x7a541142] a := rfl
    rw [E,compare_effect]
    split <;> refine ⟨rfl,rfl,?_,rfl⟩ <;>
      change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_ <;> bv_omega
  · let a := execWords callerWPrefixWords s
    have E : execWords ((callerScalarGuardWords.drop 1).take 8) s = execWords callerWSelectWords a := rfl
    rw [E]
    have Q := caller_w_select_frame a
    refine ⟨Q.2.1,Q.2.2.1,?_,congrArg (fun r => r.read 12) Q.1⟩
    rw [Q.2.2.2.2]
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+8#64=_
    bv_omega

#print axioms w_prefix_frame

end StereoApprox.Canonical
