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

theorem w_iteration_fetch (s : Arm64.State) (d m : Fin 65536)
    (pc : s.pc=0x1028ca0) (hr : s.status=.Running) (code : WCode s)
    (hp : s.mem.canRead (s.regs.read 11) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 11) = (BitVec.ofNat 16 d.val).signExtend 64)
    (hm : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val))
    (hc : s.readVReg32 9 = 0x3f200000)
    (hl : (s.regs.read 20).truncate 32 = 4081#32)
    (hh : s.readVReg32 10 = 0x41200000)
    (ho : s.mem.canWrite (s.regs.read 12) 4=true)
    (sep : ∀ j : Fin 12, ∀ i < 4, 4 ≤
      (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 12).toNat) :
    FetchTrace callerScalarGuardWords s := by
  apply fetch_trace_of_prefixes
  intro j
  have hj : j.val < 12 := j.isLt
  let k : Fin 12 := ⟨j.val,hj⟩
  let t := execWords (callerScalarGuardWords.take j.val) s
  have H : ∃ i, Arm64.decode callerScalarGuardWords[j.val]=some i ∧
      t.status=.Running ∧ t.pc.toNat%4=0 ∧ t.mem.canExec t.pc 4=true ∧
      t.mem.read32 t.pc=callerScalarGuardWords[j.val] := by
    by_cases h0 : j.val=0
    · have E : t=s := by unfold t; rw [h0]; rfl
      rw [E]
      apply w_fetch_at s s k code hr rfl rfl
      change s.pc=0x1028ca0#64+BitVec.ofNat 64 (4*j.val)
      rw [h0,pc]; decide
    · by_cases h9 : j.val≤9
      · let a := execWords [0x78c0256a] s
        let q : Fin 9 := ⟨j.val-1,by omega⟩
        have A := w_fetch_prefix s hp
        have B := w_prefix_frame a q
        have E : t=execWords ((callerScalarGuardWords.drop 1).take q.val) a := by
          unfold t a q
          have L : callerScalarGuardWords.take j.val =
            [0x78c0256a] ++ (callerScalarGuardWords.drop 1).take (j.val-1) := by
            have J : j.val = (j.val-1)+1 := by omega
            conv => lhs; rw [J]
            rfl
          rw [L]
          unfold execWords
          rw [List.foldl_append]
        have M : t.mem=s.mem := by rw [E]; exact B.1.trans A.1
        have S : t.status=s.status := by rw [E]; exact B.2.1.trans A.2.1
        have P : t.pc=0x1028ca0#64+BitVec.ofNat 64 (4*j.val) := by
          rw [E,B.2.2.1]
          change (execWords (callerScalarGuardWords.take 1) s).pc+BitVec.ofNat 64 (4*(j.val-1))=_
          rw [A.2.2.1,pc]
          have N : 4*j.val=4+4*(j.val-1) := by omega
          rw [N,BitVec.ofNat_add]
          bv_omega
        exact w_fetch_at s t k code hr M S P
      · let a := execWords (callerScalarGuardWords.take 10) s
        have A := caller_w_stored s d m hp hd hm hc hl hh ho
        have B := caller_w_stored_frame s hp ho
        have C : WCode a := by
          intro z
          have H := w_code_after_store s (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) code sep z
          change (s.mem.write32 (s.regs.read 12) (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val))).read32 _ = _ ∧
            (s.mem.write32 (s.regs.read 12) (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val))).canExec _ 4=true at H
          change a.mem.read32 _ = _ ∧ a.mem.canExec _ 4=true
          rw [A.1]; exact H
        have R : a.status=.Running := A.2.2.2.trans hr
        have J : j.val=10 ∨ j.val=11 := by omega
        rcases J with J|J
        · have E : t=a := by unfold t a; rw [J]
          rw [E]
          apply w_fetch_at a a k C R rfl rfl
          change (execWords (callerScalarGuardWords.take 10) s).pc=0x1028ca0#64+BitVec.ofNat 64 (4*j.val)
          rw [B.2.2.2.2.2,pc,J]; decide
        · let b := execWords [0xf1000529] a
          have E : t=b := by unfold t b a; rw [J]; rfl
          rw [E]
          apply w_fetch_at a b k C R rfl rfl
          change a.pc+4#64=0x1028ca0#64+BitVec.ofNat 64 (4*j.val)
          unfold a
          rw [B.2.2.2.2.2,pc,J]; decide
  obtain ⟨i,hi,hstatus,halign,hex,hword⟩ := H
  exact ⟨⟨i,hi⟩,hstatus,halign,hex,hword⟩

#print axioms w_iteration_fetch

def WCodeSeparated (n : Nat) (s : Arm64.State) : Prop :=
  ∀ k < n, ∀ j : Fin 12, ∀ i < 4,
    4 ≤ (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (s.regs.read 12+BitVec.ofNat 64 (4*k))).toNat

/-- Fetched hardware execution of the counted scalar denominator loop from
one loaded-code and data invariant. -/
theorem w_loop_reach (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WLoopHead m src (n+1) s) (hn : n+1 < 2^64)
    (hr : s.status=.Running) (code : WCode s) (sep : WCodeSeparated (n+1) s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN wStep (n+1) s) s := by
  induction n generalizing s src
  all_goals
    have R := h.reads 0 (by omega)
    have V := h.values 0 (by omega)
    have W := h.writes 0 (by omega)
    simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at R V W
    have S : ∀ j : Fin 12, ∀ i < 4, 4 ≤
        (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 12).toNat := by
      intro j i hi
      simpa using sep 0 (by omega) j i hi
    have F := w_iteration_fetch s (src 0) m h.pc hr code R V h.minimum h.scale h.range h.placeholder W S
    have H := fetched_trace callerScalarGuardWords s F
  · exact H
  · rename_i n ih
    let t := wStep s
    have I := caller_w_iteration s (src 0) m h.pc R V h.minimum h.scale h.range h.placeholder W
    have L := w_loop_step m src (n+1) s h hn
    have C : WCode t := by
      intro j
      have C := w_code_after_store s (fastPreW (BitVec.ofNat 16 (src 0).val) (BitVec.ofNat 16 m.val)) code S j
      change t.mem.read32 _ = _ ∧ t.mem.canExec _ 4=true
      change (execWords callerScalarGuardWords s).mem.read32 _ = _ ∧ (execWords callerScalarGuardWords s).mem.canExec _ 4=true
      rw [I.1]
      exact C
    have Sep : WCodeSeparated (n+1) t := by
      intro k hk j i hi
      have B : t.regs.read 12=s.regs.read 12+4#64 := I.2.2.1
      rw [B]
      have E : s.regs.read 12+4#64+BitVec.ofNat 64 (4*k)=
          s.regs.read 12+BitVec.ofNat 64 (4*(k+1)) := by
        rw [Nat.mul_succ,BitVec.ofNat_add]; bv_omega
      rw [E]
      exact sep (k+1) (by omega) j i hi
    apply Core.Reach.trans H
    intro u hu
    subst u
    exact ih (fun j => src (j+1)) t (L.2.2.2.2 (by omega)) (by omega)
      (L.2.1.trans hr) C Sep

#print axioms w_loop_reach

theorem w_loop_hardware_exact (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WLoopHead m src (n+1) s) (hn : 4*(n+1) < 2^64)
    (hr : s.status=.Running) (code : WCode s) (sep : WCodeSeparated (n+1) s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => ExactPhase wBase 1 (n+1)
        (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t ∧
        t.pc=0x1028cd0 ∧ t.regs.read 9=0 ∧ t.status=.Running) s := by
  apply Core.Reach.mono _ (w_loop_reach m src n s h (by omega) hr code sep)
  intro t ht
  subst t
  have H := w_loop_exact m src n s h hn
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.trans hr⟩

#print axioms w_loop_hardware_exact

end StereoApprox.Canonical
