import CanonicalCallerWVectorIteration

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

structure WVectorHead (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x1028be0
  count : s.regs.read 13=BitVec.ofNat 64 (8*n)
  bound : n≤324
  minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val)
  offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16
  range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16
  scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32
  placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32
  reads : ∀ j<2*n, s.mem.canRead (wVectorIn s+BitVec.ofNat 64 (8*j)) 8=true
  values : ∀ j<8*n, s.mem.read16 (wVectorIn s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val
  writes : ∀ j<2*n, s.mem.canWrite (wVectorOut s+BitVec.ofNat 64 (16*j)) 16=true
  separate : ∀ j<8*n, ∀ k<n, ∀ i<2,
    32≤(wVectorIn s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (wVectorOut s+BitVec.ofNat 64 (32*k))).toNat

private theorem write128_mono (mem : Memory) (a : BitVec 64) (v : BitVec 128) :
    MemMono mem (mem.write128 a v) := by
  unfold Memory.write128
  exact MemMono.trans (memMono_writeSized mem .X64 a (v.extractLsb' 0 64))
    (memMono_writeSized _ .X64 _ _)

private theorem mono_read {mem mem' : Memory} (h : MemMono mem mem')
    (p : BitVec 64) (n : Nat) (hr : mem.canRead p n=true) : mem'.canRead p n=true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,Bool.and_eq_true,Bool.not_eq_true'] at hr ⊢
    have R := ih (p+1#64) (by
      simp only [Memory.canRead,Bool.and_eq_true]
      exact ⟨hr.1.2,hr.2.2⟩)
    simp only [Memory.canRead,Bool.and_eq_true] at R
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rw [h.1]; exact hr.1.1
    · exact R.1
    · cases e : mem'.isLazyFree p
      · rfl
      · have E := h.2 p e
        rw [E] at hr
        simp at hr
    · exact R.2

private theorem mono_write {mem mem' : Memory} (h : MemMono mem mem') (p : BitVec 64) (n : Nat) :
    mem'.canWrite p n=mem.canWrite p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.canWrite,Memory.allPerm]
    rw [h.1]
    exact congrArg (fun b => (mem.perm p).w && !(mem.perm p).x && b) (ih (p+1#64))

#print axioms mono_read
#print axioms mono_write

theorem w_vector_loop_step (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WVectorHead m src (n+1) s) :
    let t := wVectorStep s
    ExactStep wVectorOut 8 (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t ∧
    t.status=s.status ∧ t.pc=(if n=0 then 0x1028c70 else 0x1028be0) ∧
    t.regs.read 13=BitVec.ofNat 64 (8*n) ∧
    (0<n → WVectorHead m (fun j => src (j+8)) n t) ∧
    wVectorIn t=wVectorIn s+16#64 ∧
    (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 → t.readVReg128 r=s.readVReg128 r) ∧
    MemMono s.mem t.mem ∧ t.sp=s.sp := by
  have R0 := h.reads 0 (by omega)
  have R1 := h.reads 1 (by omega)
  have W0 := h.writes 0 (by omega)
  have W1 := h.writes 1 (by omega)
  simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at R0 W0
  have E1 : wVectorIn s+BitVec.ofNat 64 (8*1)=s.regs.read 11 := by unfold wVectorIn; bv_omega
  have E2 : wVectorOut s+BitVec.ofNat 64 (16*1)=s.regs.read 12 := by unfold wVectorOut; bv_omega
  rw [E1] at R1
  rw [E2] at W1
  have I := w_vector_iteration s m src h.pc R0 R1 (fun j hj => h.values j (by omega))
    h.minimum h.offset h.range h.scale h.placeholder W0 W1
  let t := wVectorStep s
  have F : ExactStep wVectorOut 8 (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t := I.1
  have C : t.regs.read 13=BitVec.ofNat 64 (8*n) := by
    rw [I.2.1,h.count,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega
  have P : t.pc=(if n=0 then 0x1028c70 else 0x1028be0) := by
    rw [I.2.2.2.2.2.2.1,h.count]
    have J : BitVec.ofNat 64 (8*(n+1))=8#64 ↔ n=0 := by
      constructor
      · intro e
        have H := congrArg BitVec.toNat e
        have := h.bound
        simp [Nat.mod_eq_of_lt (show 8*(n+1)<2^64 by omega)] at H
        omega
      · intro e; rw [e]; try decide
    change (if BitVec.ofNat 64 (8*(n+1))=8#64 then 0x1028c70 else 0x1028be0)=_
    by_cases z : n=0
    · rw [ite_eq_left (J.mpr z),ite_eq_left z]
    · rw [ite_eq_right (fun he => z (J.mp he)),ite_eq_right z]
  have SA : wVectorIn t=wVectorIn s+16#64 := by unfold wVectorIn; rw [I.2.2.1]; bv_omega
  have SB : wVectorOut t=wVectorOut s+32#64 := F.next
  have In8 (j : Nat) : wVectorIn t+BitVec.ofNat 64 (8*j)=wVectorIn s+BitVec.ofNat 64 (8*(j+2)) := by
    rw [SA,Nat.mul_add,BitVec.ofNat_add]; bv_omega
  have In2 (j : Nat) : wVectorIn t+BitVec.ofNat 64 (2*j)=wVectorIn s+BitVec.ofNat 64 (2*(j+8)) := by
    rw [SA,Nat.mul_add,BitVec.ofNat_add]; bv_omega
  have Out16 (j : Nat) : wVectorOut t+BitVec.ofNat 64 (16*j)=wVectorOut s+BitVec.ofNat 64 (16*(j+2)) := by
    rw [SB,Nat.mul_add,BitVec.ofNat_add]; bv_omega
  have Out32 (j : Nat) : wVectorOut t+BitVec.ofNat 64 (32*j)=wVectorOut s+BitVec.ofNat 64 (32*(j+1)) := by
    rw [SB,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
  have Mono : MemMono s.mem t.mem := by
    rw [I.2.2.2.2.2.2.2.1]
    exact MemMono.trans (write128_mono _ _ _) (write128_mono _ _ _)
  refine ⟨F,I.2.2.2.1,P,C,?_,SA,I.2.2.2.2.1,I.2.2.2.2.2.1,Mono,I.2.2.2.2.2.2.2.2⟩
  intro hn
  refine ⟨by rw [P,ite_eq_right (by omega)],C,by have := h.bound; omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj; rw [I.2.2.2.2.2.1 1 (by decide)]; exact h.minimum j hj
  · intro j hj; rw [I.2.2.2.2.2.1 11 (by decide)]; exact h.offset j hj
  · intro j hj; rw [I.2.2.2.2.2.1 12 (by decide)]; exact h.range j hj
  · intro j hj; rw [I.2.2.2.2.2.1 18 (by decide)]; exact h.scale j hj
  · intro j hj; rw [I.2.2.2.2.2.1 19 (by decide)]; exact h.placeholder j hj
  · intro j hj
    rw [In8]; exact mono_read Mono _ _ (h.reads (j+2) (by omega))
  · intro j hj
    rw [In2]
    have E : t.mem.read16 (wVectorIn s+BitVec.ofNat 64 (2*(j+8))) =
        s.mem.read16 (wVectorIn s+BitVec.ofNat 64 (2*(j+8))) := by
      unfold Memory.read16
      rw [F.other _ (by simpa using h.separate (j+8) (by omega) 0 (by omega) 0 (by decide)),
        F.other _ (by simpa using h.separate (j+8) (by omega) 0 (by omega) 1 (by decide))]
    rw [E,h.values (j+8) (by omega)]
  · intro j hj
    rw [Out16,mono_write Mono]
    exact h.writes (j+2) (by omega)
  · intro j hj k hk i hi
    rw [In2,Out32]
    exact h.separate (j+8) (by omega) (k+1) (by omega) i hi

#print axioms w_vector_loop_step

theorem w_vector_loop_trace (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WVectorHead m src (n+1) s) :
    ExactTrace wVectorStep wVectorOut 8 (n+1)
      (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s ∧
    (runN wVectorStep (n+1) s).pc=0x1028c70 ∧
    (runN wVectorStep (n+1) s).regs.read 13=0 ∧
    (runN wVectorStep (n+1) s).status=s.status ∧
    wVectorIn (runN wVectorStep (n+1) s)=wVectorIn s+BitVec.ofNat 64 (16*(n+1)) ∧
    (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → (runN wVectorStep (n+1) s).regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 →
      (runN wVectorStep (n+1) s).readVReg128 r=s.readVReg128 r) ∧
    MemMono s.mem (runN wVectorStep (n+1) s).mem ∧ (runN wVectorStep (n+1) s).sp=s.sp := by
  induction n generalizing s src with
  | zero =>
    have H := w_vector_loop_step m src 0 s h
    exact ⟨⟨H.1,trivial⟩,H.2.2.1,H.2.2.2.1,H.2.1,H.2.2.2.2.2⟩
  | succ n ih =>
    have H := w_vector_loop_step m src (n+1) s h
    have R := ih (fun j => src (j+8)) (wVectorStep s) (H.2.2.2.2.1 (by omega))
    refine ⟨⟨H.1,R.1⟩,R.2.1,R.2.2.1,R.2.2.2.1.trans H.2.1,?_,?_,?_,?_,?_⟩
    · change wVectorIn (runN wVectorStep (n+1) (wVectorStep s))=_
      rw [R.2.2.2.2.1,H.2.2.2.2.2.1,Nat.mul_succ,BitVec.ofNat_add]
      bv_omega
    · intro r h13 h12 h11
      exact (R.2.2.2.2.2.1 r h13 h12 h11).trans (H.2.2.2.2.2.2.1 r h13 h12 h11)
    · intro r hr
      exact (R.2.2.2.2.2.2.1 r hr).trans (H.2.2.2.2.2.2.2.1 r hr)
    · exact MemMono.trans H.2.2.2.2.2.2.2.2.1 R.2.2.2.2.2.2.2.1
    · exact R.2.2.2.2.2.2.2.2.trans H.2.2.2.2.2.2.2.2.2

theorem w_vector_loop_exact (m : Fin 65536) (src : Nat → Fin 65536) (n : Nat)
    (s : Arm64.State) (h : WVectorHead m src (n+1) s) :
    ExactPhase wVectorOut 8 (n+1)
      (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s
      (runN wVectorStep (n+1) s) ∧
    (runN wVectorStep (n+1) s).pc=0x1028c70 ∧
    (runN wVectorStep (n+1) s).regs.read 13=0 ∧
    (runN wVectorStep (n+1) s).status=s.status ∧
    wVectorIn (runN wVectorStep (n+1) s)=wVectorIn s+BitVec.ofNat 64 (16*(n+1)) ∧
    (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → (runN wVectorStep (n+1) s).regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 →
      (runN wVectorStep (n+1) s).readVReg128 r=s.readVReg128 r) ∧
    MemMono s.mem (runN wVectorStep (n+1) s).mem ∧ (runN wVectorStep (n+1) s).sp=s.sp := by
  have T := w_vector_loop_trace m src n s h
  have B : 4*8*(n+1)<2^64 := by have := h.bound; omega
  exact ⟨exact_phase wVectorStep wVectorOut 8 (n+1) _ s B T.1,T.2⟩

#print axioms w_vector_loop_exact

end StereoApprox.Canonical
