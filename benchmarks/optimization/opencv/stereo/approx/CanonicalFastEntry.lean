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

private theorem fast_scalar_from_exit (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hn : 0<width.val%4)
    (E : let t := runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s)
      t.pc=(if width.val/4=0 then 0x10630 else 0x10628) ∧
      t.regs.read 0=s.regs.read 0 ∧ t.regs.read 1=s.regs.read 1 ∧ t.regs.read 2=s.regs.read 2 ∧
      t.regs.read 8=BitVec.ofNat 64 width.val ∧ t.regs.read 9=BitVec.ofNat 64 (4*(width.val/4)) ∧
      t.readVReg64 0=evalFpCvt32To64 (axis32 height.val y.val) ∧ t.readVReg64 1=evalFpCvt32To64 0x447a0000 ∧
      NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem)
    (V : let t := runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s)
      (∀ j<width.val, t.mem.read32 (s.regs.read 0+BitVec.ofNat 64 (4*j))=axis32 width.val j) ∧
      (∀ j<width.val, t.mem.read32 (s.regs.read 1+BitVec.ofNat 64 (4*j))=
        fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val))) :
    FastScalarSuffix width height y src m (4*(width.val/4)) (width.val%4)
      (rowTransition64 (width.val/4) (width.val%4)
        (runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s))) := by
  let g := width.val/4
  let n := width.val%4
  let a := runN vectorLeft g (rowEntry64 g s)
  let t := rowTransition64 g n a
  have D := row64_tail_offsets width
  have T := row_transition64_tail g n a (by omega)
    E.1
    (by rw [E.2.2.2.2.2.1,E.2.2.2.2.1]; exact D.2.2.2 hn)
  have xp : t.regs.read 10=s.regs.read 0+BitVec.ofNat 64 (16*g) := by
    rw [T.2.2.2.1,E.2.1,E.2.2.2.2.2.1,D.2.1]
  have wp : t.regs.read 12=s.regs.read 1+BitVec.ofNat 64 (16*g) := by
    rw [T.2.2.2.2.1,E.2.2.1,E.2.2.2.2.2.1,D.2.1]
  have op : t.regs.read 11=s.regs.read 2+BitVec.ofNat 64 (48*g)+8#64 := by
    rw [T.2.2.1,E.2.2.2.1,E.2.2.2.2.2.1,D.1]; rfl
  have base : sBase t=s.regs.read 2+BitVec.ofNat 64 (48*g) := by unfold sBase; rw [op]; bv_omega
  have count : t.regs.read 8=BitVec.ofNat 64 n := by
    rw [T.2.2.2.2.2.1,E.2.2.2.2.1,E.2.2.2.2.2.1,D.2.2.1]
  have mono : NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem := by rw [T.2.1]; exact E.2.2.2.2.2.2.2.2
  have addr (r : BitVec 5) (hr : r=10 ∨ r=12) (j : Nat) :
      t.regs.read r+BitVec.ofNat 64 (4*j)=
        s.regs.read (if r=10 then 0 else 1)+BitVec.ofNat 64 (4*(4*g+j)) := by
    rcases hr with e|e <;> subst r
    · rw [xp,ite_eq_left rfl,add_offsets,show 16*g+4*j=4*(4*g+j) by omega]
    · rw [wp,ite_eq_right (by decide),add_offsets,show 16*g+4*j=4*(4*g+j) by omega]
  have out (j : Nat) : sBase t+BitVec.ofNat 64 (12*j)=s.regs.read 2+BitVec.ofNat 64 (12*(4*g+j)) := by
    rw [base,add_offsets,show 48*g+12*j=12*(4*g+j) by omega]
  have outZ (j : Nat) : t.regs.read 11+BitVec.ofNat 64 (12*j)=s.regs.read 2+BitVec.ofNat 64 (12*(4*g+j)+8) := by
    rw [op,show 8#64=BitVec.ofNat 64 8 by rfl,add_offsets,add_offsets]
    rw [show 48*g+(8+12*j)=12*(4*g+j)+8 by omega]
  have inRange (j : Nat) (hj : j<n) : 4*g+j<width.val := by omega
  refine ⟨T.1,count,T.2.2.2.2.2.2.1,
    T.2.2.2.2.2.2.2.1.trans E.2.2.2.2.2.2.1,
    T.2.2.2.2.2.2.2.2.trans E.2.2.2.2.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [addr 10 (by decide),ite_eq_left rfl,T.2.1]
    exact V.1 _ (inRange j hj)
  · intro j hj
    rw [addr 12 (by decide),ite_eq_right (by decide),T.2.1]
    exact V.2 _ (inRange j hj)
  · intro j hj
    rw [addr 10 (by decide),ite_eq_left rfl]
    exact mono_read mono _ _ (h.scalarReadX _ (inRange j hj))
  · intro j hj
    rw [addr 12 (by decide),ite_eq_right (by decide)]
    exact mono_read mono _ _ (h.scalarReadW _ (inRange j hj))
  · intro j hj
    rw [out,mono_write mono]
    exact h.scalarOutPair _ (inRange j hj)
  · intro j hj
    rw [outZ,mono_write mono]
    exact h.scalarOutZ _ (inRange j hj)
  · intro r hr j hj k hk i hi
    rw [addr r hr,out]
    apply h.separate
    · rcases hr with e|e <;> subst r <;> decide
    · exact inRange j hj
    · exact inRange k hk
    · exact hi

theorem fast_scalar_after_vector (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : 0<width.val/4) (hn : 0<width.val%4) :
    FastScalarSuffix width height y src m (4*(width.val/4)) (width.val%4)
      (rowTransition64 (width.val/4) (width.val%4)
        (runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s))) := by
  have E := fast_vector_exit_abi width height y src m s h hg
  exact fast_scalar_from_exit width height y src m s h hn
    ⟨by rw [ite_eq_right (by omega)]; exact E.1,E.2⟩
    (fast_vector_tail_memory width height y src m s h hg)

theorem fast_mixed_row_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : 0<width.val/4) (hn : 0<width.val%4) :
    let g := width.val/4
    let n := width.val%4
    let a := rowEntry64 g s
    let b := rowTransition64 g n (runN vectorLeft g a)
    let t := runN scalarLeft n b
    (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastPreWord width height y m src 0 j) ∧
    (∀ p, 12*width.val ≤ (p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let v := runN vectorLeft g a
  let b := rowTransition64 g n v
  have V := fast_vector_entry width height y src m s h hg
  have S := fast_scalar_after_vector width height y src m s h hg hn
  have E := fast_vector_exit_abi width height y src m s h hg
  have D := row64_tail_offsets width
  have T := row_transition64_tail g n v (by omega)
    (by rw [ite_eq_right (by omega)]; exact E.1)
    (by rw [E.2.2.2.2.2.1,E.2.2.2.2.1]; exact D.2.2.2 hn)
  have A : vBase a=s.regs.read 2 := (row_entry64_vector_regs g s (by omega)).1
  have B : sBase b=vBase a+BitVec.ofNat 64 (48*g) := by
    unfold sBase
    rw [T.2.2.1,E.2.2.2.1,E.2.2.2.2.2.1,D.1,A]
    bv_omega
  have H := fast_row_phases width height y src m g n a b (by omega)
    (fast_vector_suffix_admitted width height y src m 0 g a (by omega) V)
    (fast_scalar_suffix_admitted width height y src m (4*g) n b (by omega) S) T.2.1 B
  change (∀ j<3*width.val, (runN scalarLeft n b).mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=_) ∧ _
  rw [← A]
  exact ⟨H.1,fun p hp => (H.2 p hp).trans (congrArg (fun mem : Memory => mem.read8 p) (row_entry64_mem g s))⟩

theorem fast_vector_only_row_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : 0<width.val/4) (hn : width.val%4=0) :
    let g := width.val/4
    let a := rowEntry64 g s
    let t := rowTransition64 g 0 (runN vectorLeft g a)
    (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastPreWord width height y m src 0 j) ∧
    (∀ p, 12*width.val ≤ (p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x10684 := by
  let g := width.val/4
  let a := rowEntry64 g s
  let v := runN vectorLeft g a
  let t := rowTransition64 g 0 v
  have H := fast_vector_entry width height y src m s h hg
  have E := fast_vector_exit_abi width height y src m s h hg
  have A := fast_vector_suffix_admitted width height y src m 0 g a (by omega) H
  have F := exact_phase vectorLeft vBase 12 g _ a (by have := width.isLt; omega)
    (fast_vector_trace width height y src m 0 g a A)
  have B : vBase a=s.regs.read 2 := (row_entry64_vector_regs g s (by omega)).1
  have M := transition64_mem g 0 v
  have eq : v.regs.read 9=v.regs.read 8 := by
    rw [E.2.2.2.2.2.1,E.2.2.2.2.1,show 4*(width.val/4)=width.val by omega]
  have pc : t.pc=0x10684 := by
    unfold t rowTransition64
    rw [ite_eq_left rfl,ite_eq_right (show g≠0 by omega)]
    rw [(vector_exit64 v).1,ite_eq_left eq,E.1]
    rfl
  refine ⟨?_,?_,pc⟩
  · intro j hj
    change t.mem.read32 _=_
    rw [M,← B]
    exact F.outputs j (by omega)
  · intro p hp
    change t.mem.read8 p=_
    rw [M]
    exact (F.other p (by rw [B]; exact (by omega : 4*12*g ≤ (p-s.regs.read 2).toNat))).trans
      (congrArg (fun mem : Memory => mem.read8 p) (row_entry64_mem g s))

theorem fast_scalar_short_row (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hg : width.val/4=0) (hn : 0<width.val%4) :
    FastScalarSuffix width height y src m (4*(width.val/4)) (width.val%4)
      (rowTransition64 (width.val/4) (width.val%4)
        (runN vectorLeft (width.val/4) (rowEntry64 (width.val/4) s))) := by
  let a := rowEntry64 0 s
  have R := row_entry64_short_regs s
  have D := row64_width_dispatch width (by omega)
  have P := row_entry64_pc 0 s h.pc (by rw [h.count]; exact D.1)
    (by rw [h.count,D.2,hg])
  have M := row_entry64_mem 0 s
  have N : ((BitVec.ofNat 32 width.val).zeroExtend 64)=BitVec.ofNat 64 width.val := by
    apply BitVec.eq_of_toNat_eq
    have hw := width.isLt
    simp [Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
  apply fast_scalar_from_exit width height y src m s h hn
  · rw [hg]
    simp only [runN]
    change a.pc=_ ∧ _
    refine ⟨P,row_entry64_original_ptrs 0 s 0 (by decide),
      row_entry64_original_ptrs 0 s 1 (by decide),row_entry64_original_ptrs 0 s 2 (by decide),
      ?_,R.2.1,?_,?_,?_⟩
    · rw [R.1,h.count,N]
    · rw [R.2.2.1,h.y]
    · rw [R.2.2.2,h.z]
    · rw [M]; exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
  · rw [hg]
    change (∀ j<width.val, a.mem.read32 _=_) ∧ _
    refine ⟨?_,?_⟩
    · intro j hj; rw [M]; exact h.x j hj
    · intro j hj
      change a.mem.read32 _=_
      rw [M]; exact h.w j hj

/-- Complete decoded positive-width row execution, up to its common RET. -/
def fastKernelRow (width : Nat) (s : Arm64.State) : Arm64.State :=
  let g := width/4
  let n := width%4
  runN scalarLeft n (rowTransition64 g n (runN vectorLeft g (rowEntry64 g s)))

theorem fast_kernel_row_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val) :
    let t := fastKernelRow width.val s
    (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastPreWord width height y m src 0 j) ∧
    (∀ p, 12*width.val ≤ (p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x10684 := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let b := rowTransition64 g n (runN vectorLeft g a)
  by_cases hn : n=0
  · have H := fast_vector_only_row_exact width height y src m s h (by omega) hn
    simpa only [fastKernelRow,show width.val%4=0 by exact hn,runN] using H
  · have S : FastScalarSuffix width height y src m (4*g) n b := by
      by_cases hg : g=0
      · exact fast_scalar_short_row width height y src m s h hg (by omega)
      · exact fast_scalar_after_vector width height y src m s h (by omega) (by omega)
    have A := fast_scalar_suffix_admitted width height y src m (4*g) n b (by omega) S
    have E := fast_scalar_suffix_exit width height y src m (4*g) n b (by omega) S
    have pc : (runN scalarLeft n b).pc=0x10684 := by rw [E.2.2.2.1,ite_eq_right hn]
    change (∀ j<3*width.val, (runN scalarLeft n b).mem.read32 _=_) ∧
      (∀ p, 12*width.val ≤ (p-s.regs.read 2).toNat → (runN scalarLeft n b).mem.read8 p=s.mem.read8 p) ∧ _
    by_cases hg : g=0
    · have hs : n=width.val := by omega
      have H := exact_phase scalarLeft sBase 3 n _ b (by have := width.isLt; omega)
        (fast_scalar_trace width height y src m (4*g) n b A)
      have T := row_transition64_tail 0 n (rowEntry64 0 s) hn
        (by have D := row64_width_dispatch width hw
            have P := row_entry64_pc 0 s h.pc (by rw [h.count]; exact D.1)
              (by rw [h.count,D.2,show width.val/4=0 by exact hg])
            exact P)
        (by
          have R := row_entry64_short_regs s
          rw [R.2.1,R.1,h.count]
          have D := row64_tail_offsets width
          rw [show (4*(width.val/4))=0 by omega] at D
          have N : ((BitVec.ofNat 32 width.val).zeroExtend 64)=BitVec.ofNat 64 width.val := by
            apply BitVec.eq_of_toNat_eq
            have hw' := width.isLt
            simp [Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
          rw [N]
          exact D.2.2.2 (by omega))
      have base : sBase b=s.regs.read 2 := by
        have B : b=rowTransition64 0 n (rowEntry64 0 s) := by simp only [b,a,hg,runN]
        unfold sBase
        rw [B,T.2.2.1,row_entry64_original_ptrs 0 s 2 (by decide),(row_entry64_short_regs s).2.1]
        bv_omega
      have mem : b.mem=s.mem := by
        simp only [b,a,hg,runN,transition64_mem,row_entry64_mem]
      refine ⟨?_,?_,pc⟩
      · intro j hj
        rw [←base,H.outputs j (by omega)]
        simp only [hg,Nat.mul_zero]
      · intro p hp
        exact (H.other p (by rw [base]; exact (by omega : 4*3*n≤(p-s.regs.read 2).toNat))).trans
          (congrArg (fun mem : Memory => mem.read8 p) mem)
    · have H := fast_mixed_row_exact width height y src m s h (by omega) (by omega)
      exact ⟨H.1,H.2,pc⟩

end StereoApprox.Canonical
