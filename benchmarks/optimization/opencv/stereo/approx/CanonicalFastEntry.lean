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

end StereoApprox.Canonical
