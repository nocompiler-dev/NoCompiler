import CanonicalFastRun
import RowSetup

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Inputs to the measured projection symbol, after caller preparation. -/
structure FastKernelEntry (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State) : Prop where
  pc : s.pc=0x10590
  count : (s.regs.read 3).truncate 32=BitVec.ofNat 32 width.val
  y : s.readVReg32 0=axis32 height.val y.val
  z : s.readVReg32 1=0x447a0000
  x : ∀ j<width.val, s.mem.read32 (s.regs.read 0+BitVec.ofNat 64 (4*j))=axis32 width.val j
  w : ∀ j<width.val, s.mem.read32 (s.regs.read 1+BitVec.ofNat 64 (4*j))=
    fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)
  rx : ∀ j<width.val/4, s.mem.canRead (s.regs.read 0+BitVec.ofNat 64 (16*j)) 16=true
  rw : ∀ j<width.val/4, s.mem.canRead (s.regs.read 1+BitVec.ofNat 64 (16*j)) 16=true
  out : ∀ j<width.val/4, s.mem.canWrite (s.regs.read 2+BitVec.ofNat 64 (48*j)) 48=true
  scalarReadX : ∀ j<width.val, s.mem.canRead (s.regs.read 0+BitVec.ofNat 64 (4*j)) 4=true
  scalarReadW : ∀ j<width.val, s.mem.canRead (s.regs.read 1+BitVec.ofNat 64 (4*j)) 4=true
  scalarOutPair : ∀ j<width.val, s.mem.canWrite (s.regs.read 2+BitVec.ofNat 64 (12*j)) 8=true
  scalarOutZ : ∀ j<width.val, s.mem.canWrite (s.regs.read 2+BitVec.ofNat 64 (12*j+8)) 4=true
  separate : ∀ r : BitVec 5, r=0 ∨ r=1 → ∀ j<width.val, ∀ k<width.val, ∀ i<4,
    12 ≤ (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (s.regs.read 2+BitVec.ofNat 64 (12*k))).toNat
  vectorSeparate : ∀ r : BitVec 5, r=0 ∨ r=1 → ∀ j<width.val/4, ∀ k<width.val/4, ∀ i<16,
    48 ≤ (s.regs.read r+BitVec.ofNat 64 (16*j)+BitVec.ofNat 64 i-
      (s.regs.read 2+BitVec.ofNat 64 (48*k))).toNat

theorem fast_vector_entry (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : 0<width.val/4) :
    FastVectorSuffix width height y src m 0 (width.val/4) (rowEntry64 (width.val/4) s) := by
  let g := width.val/4
  let t := rowEntry64 g s
  have R := row_entry64_vector_regs g s (by omega)
  have M := row_entry64_mem g s
  have D := row64_width_dispatch width (by omega)
  have P := row_entry64_pc g s h.pc (by rw [h.count]; exact D.1) (by rw [h.count]; exact D.2)
  have count : t.regs.read 13=BitVec.ofNat 64 (4*g) := by rw [R.2.1,h.count,row64_width_count]
  have base : vBase t=s.regs.read 2 := R.1
  have lane (r : BitVec 5) : lane64 (t.readVReg128 r) 0=t.readVReg64 r := by
    change lane64 (t.readVReg128 r) 0=(t.readVReg128 r).truncate 64
    unfold lane64 getSimdLane
    bv_decide
  refine ⟨by rw [P,ite_eq_right (by omega)]; rfl,count,R.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [lane,R.2.2.2.2.2.1,h.y]
  · rw [lane,R.2.2.2.2.2.2.1,h.z]
  · intro j hj i hi
    rw [M,R.2.2.2.1,lane_read32 _ _ i hi,add_offsets,
      show 16*j+4*i=4*(4*j+i) by omega,Nat.zero_add]
    exact h.x (4*j+i) (by omega)
  · intro j hj i hi
    rw [M,R.2.2.1,lane_read32 _ _ i hi,add_offsets,
      show 16*j+4*i=4*(4*j+i) by omega,Nat.zero_add]
    exact h.w (4*j+i) (by omega)
  · intro j hj
    rw [M,R.2.2.2.1]
    exact h.rx j hj
  · intro j hj
    rw [M,R.2.2.1]
    exact h.rw j hj
  · intro j hj
    rw [M,base]
    exact h.out j hj
  · intro r hr j hj k hk i hi
    rw [base]
    rcases hr with e|e <;> subst r
    · rw [R.2.2.1]; exact h.vectorSeparate 1 (by decide) j hj k hk i hi
    · rw [R.2.2.2.1]; exact h.vectorSeparate 0 (by decide) j hj k hk i hi

/-- The complete vector prefix leaves the prepared scalar-tail input words intact. -/
theorem fast_vector_tail_memory (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : 0<width.val/4) :
    let t := runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s)
    (∀ j<width.val, t.mem.read32 (s.regs.read 0+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
    (∀ j<width.val, t.mem.read32 (s.regs.read 1+BitVec.ofNat 64 (4*j))=
      fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) := by
  let g := width.val/4
  let a := rowEntry64 g s
  let t := runN vectorLeft g a
  have H := fast_vector_entry width height y src m s h hg
  have A := fast_vector_suffix_admitted width height y src m 0 g a (by omega) H
  have F := exact_phase vectorLeft vBase 12 g _ a (by have := width.isLt; omega)
    (fast_vector_trace width height y src m 0 g a A)
  have M := row_entry64_mem g s
  have B : vBase a=s.regs.read 2 := (row_entry64_vector_regs g s (by omega)).1
  have sep (r : BitVec 5) (hr : r=0 ∨ r=1) (j : Nat) (hj : j<width.val)
      (i : Nat) (hi : i<4) :
      48*g ≤ (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-s.regs.read 2).toNat := by
    let p := s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i
    by_cases H : 48*g ≤ (p-s.regs.read 2).toNat
    · exact H
    · exfalso
      let k := (p-s.regs.read 2).toNat/12
      have hk : k<width.val := by dsimp [k] at *; omega
      have K := h.separate r hr j hj k hk i hi
      change 12 ≤ (p-(s.regs.read 2+BitVec.ofNat 64 (12*k))).toNat at K
      rw [show p-(s.regs.read 2+BitVec.ofNat 64 (12*k))=(p-s.regs.read 2)-BitVec.ofNat 64 (12*k) by bv_omega,
        BitVec.toNat_sub,BitVec.toNat_ofNat] at K
      have hw := width.isLt
      rw [Nat.mod_eq_of_lt (show 12*k<2^64 by omega)] at K
      have hp := (p-s.regs.read 2).isLt
      dsimp [k] at *
      omega
  have preserve (r : BitVec 5) (hr : r=0 ∨ r=1) (j : Nat) (hj : j<width.val) :
      t.mem.read32 (s.regs.read r+BitVec.ofNat 64 (4*j))=
      s.mem.read32 (s.regs.read r+BitVec.ofNat 64 (4*j)) := by
    apply read32_preserved
    intro i hi
    have E := F.other (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i)
      (by rw [B]; exact sep r hr j hj i hi)
    rw [M] at E
    exact E
  exact ⟨fun j hj => (preserve 0 (by decide) j hj).trans (h.x j hj),
    fun j hj => (preserve 1 (by decide) j hj).trans (h.w j hj)⟩

theorem row64_tail_offsets : ∀ w : Fin 2593,
    ((BitVec.ofNat 64 (4*(w.val/4))).truncate 32).zeroExtend 64 * 12 =
      BitVec.ofNat 64 (48*(w.val/4)) ∧
    (BitVec.ofNat 64 (4*(w.val/4)) <<< 2) = BitVec.ofNat 64 (16*(w.val/4)) ∧
    BitVec.ofNat 64 w.val-BitVec.ofNat 64 (4*(w.val/4))=BitVec.ofNat 64 (w.val%4) ∧
    (0<w.val%4 → BitVec.ofNat 64 (4*(w.val/4))≠BitVec.ofNat 64 w.val) := by native_decide

/-- The vector exit retains precisely the original ABI arguments used by the tail. -/
theorem fast_vector_exit_abi (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : 0<width.val/4) :
    let t := runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s)
    t.pc=0x10628 ∧ t.regs.read 0=s.regs.read 0 ∧ t.regs.read 1=s.regs.read 1 ∧
    t.regs.read 2=s.regs.read 2 ∧ t.regs.read 8=BitVec.ofNat 64 width.val ∧
    t.regs.read 9=BitVec.ofNat 64 (4*(width.val/4)) ∧
    t.readVReg64 0=evalFpCvt32To64 (axis32 height.val y.val) ∧
    t.readVReg64 1=evalFpCvt32To64 0x447a0000 ∧
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem := by
  let g := width.val/4
  let a := rowEntry64 g s
  let t := runN vectorLeft g a
  have H := fast_vector_entry width height y src m s h hg
  have E := fast_vector_suffix_exit width height y src m 0 g a (by omega) H
  have R := row_entry64_vector_regs g s (by omega)
  have M := row_entry64_mem g s
  have A (r : BitVec 5) (hr : r=0 ∨ r=1 ∨ r=2) : a.regs.read r=s.regs.read r :=
    row_entry64_original_ptrs g s r hr
  have N : ((BitVec.ofNat 32 width.val).zeroExtend 64)=BitVec.ofNat 64 width.val := by
    apply BitVec.eq_of_toNat_eq
    have hw := width.isLt
    simp [Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
  refine ⟨by rw [E.2.2.2.2.1,ite_eq_right (by omega)],
    (E.1 0 (by decide) (by decide) (by decide) (by decide)).trans (A 0 (by decide)),
    (E.1 1 (by decide) (by decide) (by decide) (by decide)).trans (A 1 (by decide)),
    (E.1 2 (by decide) (by decide) (by decide) (by decide)).trans (A 2 (by decide)),?_,?_,?_,?_,?_⟩
  · rw [E.1 8 (by decide) (by decide) (by decide) (by decide),R.2.2.2.2.2.2.2.1,h.count,N]
  · rw [E.1 9 (by decide) (by decide) (by decide) (by decide),R.2.2.2.2.2.2.2.2,h.count,row64_width_count]
  · change (t.readVReg128 0).truncate 64=_
    rw [E.2.1 0 (by decide)]
    exact R.2.2.2.2.2.1.trans (congrArg evalFpCvt32To64 h.y)
  · change (t.readVReg128 1).truncate 64=_
    rw [E.2.1 1 (by decide)]
    exact R.2.2.2.2.2.2.1.trans (congrArg evalFpCvt32To64 h.z)
  · rw [← M]; exact E.2.2.1

end StereoApprox.Canonical
