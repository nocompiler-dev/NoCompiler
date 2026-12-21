import CanonicalCallerGeometryWContract
import CanonicalCallerWContract

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure CallerBeforeGeometry (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State) : Prop where
  preparation : CallerBeforeGeometryW width m src s
  aligned : s.spAligned=true
  strideRead : s.mem.canRead (s.sp+96#64) 8=true
  baseRead : s.mem.canRead (s.sp+104#64) 8=true
  outSlot : s.mem.canWrite (s.sp+88#64) 8=true
  ySlot : s.mem.canWrite (s.sp+128#64) 16=true
  rowIndex : (s.regs.read 28).truncate 32=BitVec.ofNat 32 y.val
  heightReg : (s.regs.read 8).truncate 32=BitVec.ofNat 32 height.val
  negHalf : s.readVReg32 8=0xbf000000#32
  mode : (s.regs.read 26).truncate 32=0#32
  targetSep : CallerYStackSeparated s (s.sp+80#64) 8
  coordsSep : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val,
    CallerYStackSeparated s (s.regs.read r+BitVec.ofNat 64 (4*j)) 4
  targetRead : s.mem.canRead (s.sp+80#64) 8=true
  target : s.mem.read64 (s.sp+80#64)=0x10590#64
  count : (s.regs.read 3).truncate 32=BitVec.ofNat 32 width.val
  x : ∀ j<width.val, s.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j
  rx : ∀ j<width.val/4, s.mem.canRead (s.regs.read 19+BitVec.ofNat 64 (16*j)) 16=true
  rw : ∀ j<width.val/4, s.mem.canRead (s.regs.read 23+BitVec.ofNat 64 (16*j)) 16=true
  out : ∀ j<width.val/4, s.mem.canWrite (geometryOutput s+BitVec.ofNat 64 (48*j)) 48=true
  scalarReadX : ∀ j<width.val, s.mem.canRead (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true
  scalarReadW : ∀ j<width.val, s.mem.canRead (s.regs.read 23+BitVec.ofNat 64 (4*j)) 4=true
  scalarOutPair : ∀ j<width.val, s.mem.canWrite (geometryOutput s+BitVec.ofNat 64 (12*j)) 8=true
  scalarOutZ : ∀ j<width.val, s.mem.canWrite (geometryOutput s+BitVec.ofNat 64 (12*j+8)) 4=true
  separate : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val, ∀ k<width.val, ∀ i<4,
    12 ≤ (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (geometryOutput s+BitVec.ofNat 64 (12*k))).toNat
  vectorSeparate : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val/4, ∀ k<width.val/4, ∀ i<16,
    48 ≤ (s.regs.read r+BitVec.ofNat 64 (16*j)+BitVec.ofNat 64 i-
      (geometryOutput s+BitVec.ofNat 64 (48*k))).toNat
  stackPreserve : ∀ off : Nat, off=80 ∨ off=96 ∨ off=104 → ∀ i<8,
    4*width.val≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-s.regs.read 23).toNat
  xPreserve : ∀ j<width.val, ∀ i<4,
    4*width.val≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-s.regs.read 23).toNat
  xGeometryPreserve : ∀ j<width.val, ∀ i<4,
    16≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-(s.sp+112#64)).toNat ∧
    16≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-(s.sp+96#64)).toNat

theorem geometry_output_exact (s : State) (m : Fin 65536) (H : CallerRowGeometryInput m s) :
    callerRowOutput (callerGeometryEntry s)=geometryOutput s := by
  let t := callerGeometryEntry s
  have E := caller_row_geometry_exact s m H
  obtain ⟨pc,sp,status,minimum,g,v,mem,mono⟩ := E
  have S := caller_geometry_slots_read s
  unfold callerRowOutput geometryOutput
  rw [sp,mem,S.2.2.1,S.2.2.2,g 28 (by decide) (by decide)]

theorem geometry_derives_w_contract (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeGeometry width height y src m s) :
    CallerBeforeW width height y src m (callerGeometryEntry s) := by
  let t := callerGeometryEntry s
  have E := caller_row_geometry_exact s m H.preparation.geometry
  obtain ⟨pc,sp,status,minimum,g,v,mem,mono⟩ := E
  have r3 := g 3 (by decide) (by decide)
  have r8 := g 8 (by decide) (by decide)
  have r19 := g 19 (by decide) (by decide)
  have r23 := g 23 (by decide) (by decide)
  have r26 := g 26 (by decide) (by decide)
  have r28 := g 28 (by decide) (by decide)
  have R (p : BitVec 64) (n : Nat) : s.mem.canRead p n=true → t.mem.canRead p n=true := w_mono_read mono p n
  have W (p : BitVec 64) (n : Nat) : t.mem.canWrite p n=s.mem.canWrite p n := w_mono_write mono p n
  have output := geometry_output_exact s m H.preparation.geometry
  refine ⟨geometry_derives_w_preparation width m src s H.preparation,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold State.spAligned; rw [sp]; exact H.aligned
  · rw [sp]; exact R _ _ H.strideRead
  · rw [sp]; exact R _ _ H.baseRead
  · rw [sp,W]; exact H.outSlot
  · rw [sp,W]; exact H.ySlot
  · rw [r28]; exact H.rowIndex
  · rw [r8]; exact H.heightReg
  · change (t.readVReg128 8).truncate 32=_
    rw [v 8 (by decide)]; exact H.negHalf
  · rw [r26]; exact H.mode
  · unfold CallerYStackSeparated; rw [sp]; exact H.targetSep
  · intro r hr j hj
    rcases hr with rfl|rfl
    · unfold CallerYStackSeparated; rw [r19,sp]; exact H.coordsSep 19 (Or.inl rfl) j hj
    · unfold CallerYStackSeparated; rw [r23,sp]; exact H.coordsSep 23 (Or.inr rfl) j hj
  · rw [sp]; exact R _ _ H.targetRead
  · rw [sp,mem,geometry_stack_read64 s 80 (by decide)]; exact H.target
  · rw [r3]; exact H.count
  · intro j hj
    rw [r19,mem,read32_preserved _ _ _ (fun i hi => caller_geometry_slots_frame s _
      (H.xGeometryPreserve j hj i hi).1 (H.xGeometryPreserve j hj i hi).2)]
    exact H.x j hj
  · intro j hj; rw [r19]; exact R _ _ (H.rx j hj)
  · intro j hj; rw [r23]; exact R _ _ (H.rw j hj)
  · intro j hj; rw [output,W]; exact H.out j hj
  · intro j hj; rw [r19]; exact R _ _ (H.scalarReadX j hj)
  · intro j hj; rw [r23]; exact R _ _ (H.scalarReadW j hj)
  · intro j hj; rw [output,W]; exact H.scalarOutPair j hj
  · intro j hj; rw [output,W]; exact H.scalarOutZ j hj
  · intro r hr j hj k hk i hi
    rcases hr with rfl|rfl
    · rw [r19,output]; exact H.separate 19 (Or.inl rfl) j hj k hk i hi
    · rw [r23,output]; exact H.separate 23 (Or.inr rfl) j hj k hk i hi
  · intro r hr j hj k hk i hi
    rcases hr with rfl|rfl
    · rw [r19,output]; exact H.vectorSeparate 19 (Or.inl rfl) j hj k hk i hi
    · rw [r23,output]; exact H.vectorSeparate 23 (Or.inr rfl) j hj k hk i hi
  · intro off ho i hi; rw [sp,r23]; exact H.stackPreserve off ho i hi
  · intro j hj i hi; rw [r19,r23]; exact H.xPreserve j hj i hi

#print axioms geometry_derives_w_contract
end StereoApprox.Canonical
