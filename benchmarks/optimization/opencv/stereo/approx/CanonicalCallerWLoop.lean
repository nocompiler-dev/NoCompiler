import CanonicalCallerW
import CanonicalRun
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 4000000

private theorem w_view (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    view (m.write32 a v) = writeLE (view m) a v.toNat 4 := by
  have h := view_writeSized m .W32 a (v.zeroExtend 64)
  have hv : (v.zeroExtend 64).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  rw [hv] at h
  change view (m.write32 a ((v.zeroExtend 64).truncate 32)) = _ at h
  rw [show (v.zeroExtend 64).truncate 32 = v by simp] at h
  exact h

theorem w_other_byte (m : Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : 4 ≤ (p-a).toNat) : (m.write32 a v).read8 p = m.read8 p := by
  have H := congrFun (w_view m a v) p
  change (m.write32 a v).read8 p = _ at H
  rw [H, Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right (by omega)]
  rfl

theorem w_read_after_write (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view4,w_view]
  have h := NoCompiler.Rel.readLE_writeLE_in (view m) a v.toNat (w:=4) (k:=0) (n:=4) (by decide) (by decide)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt v.isLt] using h

theorem w_source_preserved (m : Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : ∀ i < 2, 4 ≤ (p + BitVec.ofNat 64 i - a).toNat) :
    (m.write32 a v).readSized .H16 true p = m.readSized .H16 true p := by
  simp only [Memory.readSized,Memory.read16]
  rw [w_other_byte _ _ _ _ (h 0 (by decide)),w_other_byte _ _ _ _ (h 1 (by decide))]

theorem w_read_permission (m : Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.canRead p 2=true) : (m.write32 a v).canRead p 2=true := by
  have M := NoCompiler.ISA.AArch64.Typed.memMono_writeSized m .W32 a (v.zeroExtend 64)
  simp only [Memory.writeSized, show (v.zeroExtend 64).truncate 32 = v by simp] at M
  simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true'] at h ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [M.1]; exact h.1.1
  · rw [M.1]; exact h.1.2
  · cases H : (m.write32 a v).isLazyFree p
    · rfl
    · have := M.2 p H
      simp_all
  · cases H : (m.write32 a v).isLazyFree (p+1#64)
    · rfl
    · have := M.2 (p+1#64) H
      simp_all
def wStep := execWords callerScalarGuardWords
def wBase (s : Arm64.State) := s.regs.read 12

/-- Single-entry contract for the remaining scalar elements, allowing modular
addresses with explicit source/output byte separation. -/
structure WLoopHead (m : Fin 65536) (src : Nat → Fin 65536)
    (n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc = 0x1028ca0
  count : s.regs.read 9 = BitVec.ofNat 64 n
  minimum : s.readVReg64 0 = signedDisparity64 (BitVec.ofNat 16 m.val)
  scale : s.readVReg32 9 = 0x3f200000
  range : (s.regs.read 20).truncate 32 = 4081#32
  placeholder : s.readVReg32 10 = 0x41200000
  reads : ∀ j < n, s.mem.canRead (s.regs.read 11 + BitVec.ofNat 64 (2*j)) 2 = true
  values : ∀ j < n, s.mem.readSized .H16 true (s.regs.read 11 + BitVec.ofNat 64 (2*j)) =
    (BitVec.ofNat 16 (src j).val).signExtend 64
  writes : ∀ j < n, s.mem.canWrite (s.regs.read 12 + BitVec.ofNat 64 (4*j)) 4 = true
  separate : ∀ j < n, ∀ k < n, ∀ i < 2,
    4 ≤ (s.regs.read 11 + BitVec.ofNat 64 (2*j) + BitVec.ofNat 64 i -
      (s.regs.read 12 + BitVec.ofNat 64 (4*k))).toNat

theorem w_loop_step (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WLoopHead m src (n+1) s) (hn : n+1 < 2^64) :
    let t := wStep s
    ExactStep wBase 1 (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t ∧
    t.status = s.status ∧
    t.pc = (if n=0 then 0x1028cd0 else 0x1028ca0) ∧
    t.regs.read 9 = BitVec.ofNat 64 n ∧
    (0<n → WLoopHead m (fun j => src (j+1)) n t) := by
  have R := h.reads 0 (by omega)
  have V := h.values 0 (by omega)
  have W := h.writes 0 (by omega)
  simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at R V W
  have I := caller_w_iteration s (src 0) m h.pc R V h.minimum h.scale h.range h.placeholder W
  let t := wStep s
  have F : t.mem = s.mem.write32 (s.regs.read 12) (fastPreW (BitVec.ofNat 16 (src 0).val) (BitVec.ofNat 16 m.val)) := I.1
  have A : t.regs.read 11 = s.regs.read 11+2#64 := I.2.1
  have B : t.regs.read 12 = s.regs.read 12+4#64 := I.2.2.1
  have C : t.regs.read 9 = BitVec.ofNat 64 n := by
    change (execWords callerScalarGuardWords s).regs.read 9 = _
    rw [I.2.2.2.2.1,h.count,BitVec.ofNat_add]
    bv_omega
  have P : t.pc = (if n=0 then 0x1028cd0 else 0x1028ca0) := by
    change (execWords callerScalarGuardWords s).pc = _
    rw [I.2.2.2.2.2.2.2.2.2,h.count]
    have E : BitVec.ofNat 64 (n+1) = 1#64 ↔ n=0 := by
      constructor
      · intro e
        have H := congrArg BitVec.toNat e
        simp [Nat.mod_eq_of_lt hn] at H
        omega
      · intro e; subst n; decide
    change (if BitVec.ofNat 64 (n+1) = 1#64 then (0x1028cd0 : BitVec 64) else 0x1028ca0) = _
    simp only [E]
  have SA (j : Nat) : t.regs.read 11+BitVec.ofNat 64 (2*j) =
      s.regs.read 11+BitVec.ofNat 64 (2*(j+1)) := by
    rw [A,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega
  have SB (j : Nat) : t.regs.read 12+BitVec.ofNat 64 (4*j) =
      s.regs.read 12+BitVec.ofNat 64 (4*(j+1)) := by
    rw [B,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega
  refine ⟨⟨B,?_,?_⟩,I.2.2.2.1,P,C,?_⟩
  · intro p hp
    change t.mem.read8 p = _
    rw [F]
    exact w_other_byte _ _ _ _ hp
  · intro j hj
    have E : j=0 := by omega
    subst j
    change t.mem.read32 (s.regs.read 12+0#64) = _
    rw [BitVec.add_zero,F,w_read_after_write]
  · intro hn0
    refine ⟨by rw [P,ite_eq_right (by omega)],C,
      I.2.2.2.2.2.2.1.trans h.minimum,
      I.2.2.2.2.2.2.2.1.trans h.scale,
      (congrArg (fun v : BitVec 64 => v.truncate 32) I.2.2.2.2.2.1).trans h.range,
      I.2.2.2.2.2.2.2.2.1.trans h.placeholder,?_,?_,?_,?_⟩
    · intro j hj
      rw [SA,F]
      exact w_read_permission _ _ _ _ (h.reads (j+1) (by omega))
    · intro j hj
      rw [SA,F,w_source_preserved]
      · exact h.values (j+1) (by omega)
      · intro i hi
        have H := h.separate (j+1) (by omega) 0 (by omega) i hi
        simpa using H
    · intro j hj
      rw [SB,F]
      have H (mem : Memory) (a p : BitVec 64) (v : BitVec 32) :
          (mem.write32 a v).canWrite p 4 = mem.canWrite p 4 := by
        simpa only [Memory.writeSized, show (v.zeroExtend 64).truncate 32 = v by simp] using
          NoCompiler.ISA.AArch64.Lowering.canWrite_after_store mem .W32 a (v.zeroExtend 64) p 4
      rw [H]
      exact h.writes (j+1) (by omega)
    · intro j hj k hk i hi
      rw [SA,SB]
      exact h.separate (j+1) (by omega) (k+1) (by omega) i hi

#print axioms w_loop_step

/-- The single-entry invariant supplies every subsequent scalar loop head. -/
theorem w_loop_trace (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WLoopHead m src (n+1) s) (hn : n+1 < 2^64) :
    ExactTrace wStep wBase 1 (n+1)
      (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s ∧
    (runN wStep (n+1) s).pc = 0x1028cd0 ∧
    (runN wStep (n+1) s).regs.read 9 = 0 ∧
    (runN wStep (n+1) s).status = s.status := by
  induction n generalizing s src with
  | zero =>
    have F := w_loop_step m src 0 s h hn
    exact ⟨⟨F.1,trivial⟩,F.2.2.1,F.2.2.2.1,F.2.1⟩
  | succ n ih =>
    have F := w_loop_step m src (n+1) s h hn
    have H := ih (fun j => src (j+1)) (wStep s) (F.2.2.2.2 (by omega)) (by omega)
    exact ⟨⟨F.1,H.1⟩,H.2.1,H.2.2.1,H.2.2.2.trans F.2.1⟩

theorem w_loop_exact (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WLoopHead m src (n+1) s) (hn : 4*(n+1) < 2^64) :
    let t := runN wStep (n+1) s
    ExactPhase wBase 1 (n+1)
      (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t ∧
    t.pc = 0x1028cd0 ∧ t.regs.read 9 = 0 ∧ t.status = s.status := by
  have F := w_loop_trace m src n s h (by omega)
  exact ⟨exact_phase wStep wBase 1 (n+1) _ s (by omega) F.1,F.2⟩

#print axioms w_loop_exact

end StereoApprox.Canonical
