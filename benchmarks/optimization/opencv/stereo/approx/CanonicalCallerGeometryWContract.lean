import CanonicalCallerRowGeometryCompose
import CanonicalCallerWDispatch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def geometrySource (s : State) : BitVec 64 :=
  rowMatBase s 22+rowMatStride s 22*s.regs.read 28

def geometryOutput (s : State) : BitVec 64 :=
  rowMatBase s 27+rowMatStride s 27*s.regs.read 28

structure CallerBeforeGeometryW (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : Arm64.State) : Prop where
  geometry : CallerRowGeometryInput m s
  widthReg : (s.regs.read 3).truncate 32=BitVec.ofNat 32 width.val
  align : checkAddrSPAligned s (.Offset .sp 112#64)=true
  stack0 : s.mem.canRead (s.sp+112#64) 8=true
  stack1 : s.mem.canRead (s.sp+120#64) 8=true
  stackOutput : s.mem.canRead (s.sp+72#64) 8=true
  stackPlaceholder : s.mem.canRead (s.sp+32#64) 16=true
  stackScale : s.mem.canRead (s.sp+48#64) 16=true
  output : wSetupOutput s=s.regs.read 23
  scalarScale : s.readVReg32 9=0x3f200000
  scalarRange : (s.regs.read 20).truncate 32=4081#32
  scalarPlaceholder : s.readVReg32 10=0x41200000
  offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16
  range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16
  scale : ∀ j<4, lane32 (s.mem.read128 (s.sp+48#64)) j=0x3f200000#32
  placeholder : ∀ j<4, lane32 (s.mem.read128 (s.sp+32#64)) j=0x41200000#32
  reads : ∀ j<width.val, s.mem.canRead (geometrySource s+BitVec.ofNat 64 (2*j)) 2=true
  values : ∀ j<width.val, s.mem.read16 (geometrySource s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val
  writes : ∀ j<width.val, s.mem.canWrite (s.regs.read 23+BitVec.ofNat 64 (4*j)) 4=true
  vectorReads : ∀ j<2*(width.val/8), s.mem.canRead (geometrySource s+BitVec.ofNat 64 (8*j)) 8=true
  vectorWrites : ∀ j<2*(width.val/8), s.mem.canWrite (s.regs.read 23+BitVec.ofNat 64 (16*j)) 16=true
  separate : ∀ j<width.val, ∀ i<2,
    4*width.val≤(geometrySource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-s.regs.read 23).toNat
  stackSeparate : ∀ off : Nat, off=112 ∨ off=120 → ∀ i<8,
    4*width.val≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-s.regs.read 23).toNat
  sourcePreserve : ∀ j<width.val, ∀ i<2,
    16≤(geometrySource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-(s.sp+112#64)).toNat ∧
    16≤(geometrySource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-(s.sp+96#64)).toNat

/-- The constant/target stack slots below SP+96 are outside geometry writes. -/
theorem geometry_stack_before (s : State) (off : Nat)
    (h : off=32 ∨ off=40 ∨ off=48 ∨ off=56 ∨ off=72 ∨ off=80) (i : Nat) (hi : i<8) :
    16≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-(s.sp+112#64)).toNat ∧
    16≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-(s.sp+96#64)).toNat := by
  have I : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with h|h|h|h|h|h <;> rcases I with I|I|I|I|I|I|I|I <;>
    rw [h,I] <;> constructor <;> bv_omega

theorem geometry_stack_read64 (s : State) (off : Nat)
    (h : off=32 ∨ off=40 ∨ off=48 ∨ off=56 ∨ off=72 ∨ off=80) :
    (callerGeometrySlots s).read64 (s.sp+BitVec.ofNat 64 off)=s.mem.read64 (s.sp+BitVec.ofNat 64 off) :=
  geometry_read64_frame _ _ _ (fun i hi => caller_geometry_slots_frame s _
    (geometry_stack_before s off h i hi).1 (geometry_stack_before s off h i hi).2)

theorem geometry_stack_read128 (s : State) (off : Nat) (h : off=32 ∨ off=48) :
    (callerGeometrySlots s).read128 (s.sp+BitVec.ofNat 64 off)=s.mem.read128 (s.sp+BitVec.ofNat 64 off) := by
  unfold Memory.read128
  have E : s.sp+BitVec.ofNat 64 off+8#64=s.sp+BitVec.ofNat 64 (off+8) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [E,geometry_stack_read64 s off (by rcases h with h|h <;> rw [h] <;> decide),
    geometry_stack_read64 s (off+8) (by rcases h with h|h <;> rw [h] <;> decide)]

theorem geometry_derives_w_preparation (width : Fin 2593) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : State) (H : CallerBeforeGeometryW width m src s) :
    WPreparationInput width m src (callerGeometryEntry s) := by
  let t := callerGeometryEntry s
  have E := caller_row_geometry_exact s m H.geometry
  obtain ⟨pc,sp,status,minimum,g,v,mem,mono⟩ := E
  have S := caller_geometry_slots_read s
  have r3 := g 3 (by decide) (by decide)
  have r20 := g 20 (by decide) (by decide)
  have r23 := g 23 (by decide) (by decide)
  have r28 := g 28 (by decide) (by decide)
  have R (p : BitVec 64) (n : Nat) : s.mem.canRead p n=true → t.mem.canRead p n=true := w_mono_read mono p n
  have W (p : BitVec 64) (n : Nat) : t.mem.canWrite p n=s.mem.canWrite p n := w_mono_write mono p n
  have source : wSetupSource t=geometrySource s := by
    unfold wSetupSource geometrySource
    rw [sp,mem,S.1,S.2.1,r28]
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,minimum,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r3]; exact H.widthReg
  · change t.spAligned=true
    unfold State.spAligned; rw [sp]; exact H.align
  · rw [sp]; exact R _ _ H.stack0
  · rw [sp]; exact R _ _ H.stack1
  · rw [sp]; exact R _ _ H.stackOutput
  · rw [sp]; exact R _ _ H.stackPlaceholder
  · rw [sp]; exact R _ _ H.stackScale
  · unfold wSetupOutput
    rw [sp,mem,geometry_stack_read64 s 72 (by decide),r23]
    exact H.output
  · change (t.readVReg128 9).truncate 32=_
    rw [v 9 (by decide)]; exact H.scalarScale
  · rw [r20]; exact H.scalarRange
  · change (t.readVReg128 10).truncate 32=_
    rw [v 10 (by decide)]; exact H.scalarPlaceholder
  · intro j hj; rw [v 11 (by decide)]; exact H.offset j hj
  · intro j hj; rw [v 12 (by decide)]; exact H.range j hj
  · intro j hj; rw [sp,mem,geometry_stack_read128 s 48 (by decide)]; exact H.scale j hj
  · intro j hj; rw [sp,mem,geometry_stack_read128 s 32 (by decide)]; exact H.placeholder j hj
  · intro j hj; rw [source]; exact R _ _ (H.reads j hj)
  · intro j hj
    rw [source,mem]
    unfold Memory.read16
    rw [caller_geometry_slots_frame s _ (H.sourcePreserve j hj 0 (by decide)).1 (H.sourcePreserve j hj 0 (by decide)).2,
      caller_geometry_slots_frame s _ (H.sourcePreserve j hj 1 (by decide)).1 (H.sourcePreserve j hj 1 (by decide)).2]
    exact H.values j hj
  · intro j hj; rw [r23,W]; exact H.writes j hj
  · intro j hj; rw [source]; exact R _ _ (H.vectorReads j hj)
  · intro j hj; rw [r23,W]; exact H.vectorWrites j hj
  · intro j hj i hi; rw [source,r23]; exact H.separate j hj i hi
  · intro off ho i hi; rw [sp,r23]; exact H.stackSeparate off ho i hi

#print axioms geometry_derives_w_preparation
end StereoApprox.Canonical
