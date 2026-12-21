import CanonicalCallerGeometryContract
import CanonicalCallerOuterLive

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem fast_caller_geometry_outer_live (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeGeometry width height y src m s) (hw : 0<width.val) :
    callerOuterLive (runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords
        (callerYModeEntry (wPreparation width.val (callerGeometryEntry s)))))))=callerOuterLive s := by
  let a := callerGeometryEntry s
  let b := wPreparation width.val a
  let c := callerYModeEntry b
  have A := geometry_derives_w_contract width height y src m s H
  have B := w_derives_y_contract width height y src m a A hw
  have C := caller_y_derives_kernel_contract width height y src m b B
  obtain ⟨_,sp,_,_,g,v,_,_⟩ := caller_row_geometry_exact s m H.preparation.geometry
  have ga : callerOuterLive a=callerOuterLive s := by
    simp only [callerOuterLive,kernelLiveSIMD,Prod.mk.injEq]
    exact ⟨sp,g 19 (by decide) (by decide),g 20 (by decide) (by decide),
      g 21 (by decide) (by decide),g 22 (by decide) (by decide),g 23 (by decide) (by decide),
      g 25 (by decide) (by decide),g 26 (by decide) (by decide),g 27 (by decide) (by decide),
      g 28 (by decide) (by decide),g 29 (by decide) (by decide),
      v 8 (by decide),v 9 (by decide),v 10 (by decide),v 11 (by decide),
      v 12 (by decide),v 13 (by decide),v 14 (by decide)⟩
  have L := w_preparation_live a width.val
  change wLive b=wLive a at L
  simp only [wLive,Prod.mk.injEq] at L
  obtain ⟨sp,_,_,r19,r21,r22,r23,r25,r26,r28,r29,v8,v13,v14,r20,v9,v10,v11,v12,r27⟩ := L
  have wb : callerOuterLive b=callerOuterLive a := by
    simp only [callerOuterLive,kernelLiveSIMD,Prod.mk.injEq]
    exact ⟨sp,r19,r20,r21,r22,r23,r25,r26,
      r27,r28,r29,v8,v9,v10,v11,v12,v13,v14⟩
  obtain ⟨_,_,sp,_,_,_,_,g,v,_⟩ := caller_y_mode_exact b height y B.pc B.aligned
    B.strideRead B.baseRead B.outSlot B.ySlot B.rowIndex B.heightReg B.negHalf B.mode
  have yc : callerOuterLive c=callerOuterLive b := by
    simp only [callerOuterLive,kernelLiveSIMD,Prod.mk.injEq]
    exact ⟨sp,g 19 (by decide) (by decide) (by decide),g 20 (by decide) (by decide) (by decide),
      g 21 (by decide) (by decide) (by decide),g 22 (by decide) (by decide) (by decide),
      g 23 (by decide) (by decide) (by decide),g 25 (by decide) (by decide) (by decide),
      g 26 (by decide) (by decide) (by decide),g 27 (by decide) (by decide) (by decide),
      g 28 (by decide) (by decide) (by decide),g 29 (by decide) (by decide) (by decide),
      v 8 (by decide) (by decide),v 9 (by decide) (by decide),v 10 (by decide) (by decide),
      v 11 (by decide) (by decide),v 12 (by decide) (by decide),v 13 (by decide) (by decide),
      v 14 (by decide) (by decide)⟩
  exact (fast_caller_row_outer_live width height y src m c C hw).trans (yc.trans (wb.trans ga))

#print axioms fast_caller_geometry_outer_live
end StereoApprox.Canonical
