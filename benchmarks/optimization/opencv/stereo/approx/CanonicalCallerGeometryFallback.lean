import CanonicalCallerGeometryContract
import CanonicalCallerWFallbackContract

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure CallerBeforeGeometryFallback (width : Fin 2593) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : State) : Prop where
  widthRead : s.mem.canRead (s.regs.read 22+12#64) 4=true
  widthValue : s.mem.read32 (s.regs.read 22+12#64)=BitVec.ofNat 32 width.val
  positive : (s.mem.read32 (s.regs.read 22+12#64)).slt 1#32=false
  yRead : s.mem.canRead (s.sp+128#64) 16=true
  outRead : s.mem.canRead (s.sp+88#64) 8=true
  cap : s.readVReg64 13=0x3fe4000000000000
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  sourceSep : ∀ j<width.val, CallerYStackSeparated s (geometrySource s+BitVec.ofNat 64 (2*j)) 2
  widthSep : CallerYStackSeparated s (s.regs.read 22+12#64) 4
  minSep : CallerYStackSeparated s (s.regs.read 29+(-56#64)) 8
  stackProtect : ∀ i<56, 12*width.val≤(s.sp+88#64+BitVec.ofNat 64 i-geometryOutput s).toNat
  minProtect : ∀ i<8, 12*width.val≤(s.regs.read 29+(-56#64)+BitVec.ofNat 64 i-geometryOutput s).toNat
  widthProtect : ∀ i<4, 12*width.val≤(s.regs.read 22+12#64+BitVec.ofNat 64 i-geometryOutput s).toNat
  sourceProtect : ∀ j<width.val, ∀ i<2, 12*width.val≤(geometrySource s+BitVec.ofNat 64 (2*j)+
    BitVec.ofNat 64 i-geometryOutput s).toNat
  coordProtect : ∀ j<width.val, ∀ i<4, 12*width.val≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+
    BitVec.ofNat 64 i-geometryOutput s).toNat
  separateSource : ∀ j<width.val, ∀ k<width.val, ∀ i<2,
    12≤(geometrySource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (geometryOutput s+BitVec.ofNat 64 (12*k))).toNat
  widthGeometrySep : ∀ i<4,
    16≤(s.regs.read 22+12#64+BitVec.ofNat 64 i-(s.sp+112#64)).toNat ∧
    16≤(s.regs.read 22+12#64+BitVec.ofNat 64 i-(s.sp+96#64)).toNat

theorem geometry_derives_w_fallback (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeGeometry width height y src m s) (F : CallerBeforeGeometryFallback width m src s)
    (P : WFallbackPreserved width s) :
    CallerBeforeYFallback width m src (callerGeometryEntry s) ∧
      WFallbackPreserved width (callerGeometryEntry s) := by
  let t := callerGeometryEntry s
  have E := caller_row_geometry_exact s m H.preparation.geometry
  obtain ⟨pc,sp,status,minimum,g,v,mem,mono⟩ := E
  have S := caller_geometry_slots_read s
  have r19 := g 19 (by decide) (by decide)
  have r21 := g 21 (by decide) (by decide)
  have r22 := g 22 (by decide) (by decide)
  have r23 := g 23 (by decide) (by decide)
  have r25 := g 25 (by decide) (by decide)
  have r28 := g 28 (by decide) (by decide)
  have r29 := g 29 (by decide) (by decide)
  have R (p : BitVec 64) (n : Nat) : s.mem.canRead p n=true → t.mem.canRead p n=true := w_mono_read mono p n
  have output := geometry_output_exact s m H.preparation.geometry
  have source : callerRowSource t=geometrySource s := by unfold callerRowSource geometrySource; rw [sp,mem,S.1,S.2.1,r28]
  have wc : t.mem.read32 (t.regs.read 22+12#64)=s.mem.read32 (s.regs.read 22+12#64) := by
    rw [r22,mem]
    exact read32_preserved _ _ _ (fun i hi => caller_geometry_slots_frame s _ (F.widthGeometrySep i hi).1 (F.widthGeometrySep i hi).2)
  have WP := geometry_derives_w_preparation width m src s H.preparation
  refine ⟨⟨?_,wc.trans F.widthValue,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  · rw [r22]; exact R _ _ F.widthRead
  · rw [wc]; exact F.positive
  · rw [r29]; exact R _ _ H.preparation.geometry.minRead
  · rw [r29,mem,geometry_read64_frame _ _ _ (fun i hi => caller_geometry_slots_frame s _
      (H.preparation.geometry.minSourceSep i hi) (H.preparation.geometry.minOutputSep i hi))]
    exact H.preparation.geometry.minValue
  · rw [sp]; exact R _ _ F.yRead
  · rw [sp]; exact R _ _ F.outRead
  · exact WP.stack0
  · exact WP.stack1
  · change (t.readVReg128 13).truncate 64=_
    rw [v 13 (by decide)]; exact F.cap
  · change (t.readVReg128 14).truncate 64=_
    rw [v 14 (by decide)]; exact F.one
  · rw [r21]; exact F.z
  · rw [r25]; exact F.sentinel
  · intro j hj
    change (t.mem.read16 (callerRowSource t+BitVec.ofNat 64 (2*j))).signExtend 64=_
    exact congrArg (fun d : BitVec 16 => d.signExtend 64) (WP.values j hj)
  · exact WP.reads
  · intro j hj; unfold CallerYStackSeparated; rw [source,sp]; exact F.sourceSep j hj
  · unfold CallerYStackSeparated; rw [r22,sp]; exact F.widthSep
  · unfold CallerYStackSeparated; rw [r29,sp]; exact F.minSep
  · intro i hi; rw [sp,output]; exact F.stackProtect i hi
  · intro i hi; rw [r29,output]; exact F.minProtect i hi
  · intro i hi; rw [r22,output]; exact F.widthProtect i hi
  · intro j hj i hi; rw [source,output]; exact F.sourceProtect j hj i hi
  · intro j hj i hi; rw [r19,output]; exact F.coordProtect j hj i hi
  · intro j hj k hk i hi; rw [source,output]; exact F.separateSource j hj k hk i hi
  · intro i hi; rw [r22,r23]; exact P.widthField i hi
  · intro i hi; rw [r29,r23]; exact P.minimum i hi

#print axioms geometry_derives_w_fallback
end StereoApprox.Canonical
