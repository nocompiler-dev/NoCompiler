import CanonicalCallerGeometryFallback
import CanonicalCallerRowGeometryFetch
import CanonicalCallerBeforeWFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem fast_caller_before_geometry_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeGeometry width height y src m s)
    (F : CallerBeforeGeometryFallback width m src s) (P : WFallbackPreserved width s)
    (hw : 0<width.val) (hr : s.status=.Running)
    (gc : CallerGeometryCode s) (gsep : CallerGeometryCodeSeparated s)
    (wc : WPreparationCode s) (wsep : WPreparationSeparated width.val s)
    (yc : ReferenceSliceCode s 0x1028cd0 callerYSetupWords)
    (mc : ReferenceSliceCode s 0x1028ce8 callerModeWords)
    (cc : FastCallCode s) (kc : FastKernelCode s)
    (fc : FallbackSetupCode s) (lc : FallbackLoopCode s)
    (stackSep : ∀ p, s.mem.canExec p 4=true → CallerYStackSeparated s p 4)
    (outSep : ∀ p, s.mem.canExec p 4=true → ∀ i<4,
      12*width.val≤(p+BitVec.ofNat 64 i-geometryOutput s).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN fallbackStep width.val (callerFallbackEntry
        (fastKernelReturn width.val (execWords callerCallWords
          (callerYModeEntry (wPreparation width.val (callerGeometryEntry s))))))) s := by
  let a := callerGeometryEntry s
  have H0 := geometry_derives_w_contract width height y src m s H
  have V := geometry_derives_w_fallback width height y src m s H F P
  have E := caller_row_geometry_exact s m H.preparation.geometry
  obtain ⟨pc,sp,status,minimum,g,v,mem,mono⟩ := E
  have output := geometry_output_exact s m H.preparation.geometry
  have r23 := g 23 (by decide) (by decide)
  have X (p : BitVec 64) := Adequacy.canExec_congr (m:=s.mem) (m':=a.mem) mono.1 p 4
  have T (p : BitVec 64) (h : s.mem.canExec p 4=true) :
      a.mem.read32 p=s.mem.read32 p ∧ a.mem.canExec p 4=true := by
    refine ⟨read32_preserved _ _ _ (fun i hi => ?_),(X p).trans h⟩
    rw [mem]
    exact caller_geometry_slots_frame s _ (gsep p h i hi).1 (gsep p h i hi).2
  have S (addr : BitVec 64) (ws : List (BitVec 32)) (code : ReferenceSliceCode s addr ws) :
      ReferenceSliceCode a addr ws := by
    intro j
    have A := T _ (code j).2
    exact ⟨A.1.trans (code j).1,A.2⟩
  have AW : WPreparationCode a := by
    refine ⟨S _ _ wc.dispatch,S _ _ wc.small,S _ _ wc.vectorLoad,S _ _ wc.vectorGeometry,
      S _ _ wc.vectorSuffix,S _ _ wc.vectorLoop,S _ _ wc.vectorTail,
      S _ _ wc.scalarLoad,S _ _ wc.scalarRest,?_⟩
    intro j
    have A := T _ (wc.scalarLoop j).2
    exact ⟨A.1.trans (wc.scalarLoop j).1,A.2⟩
  have AWS : WPreparationSeparated width.val a := by
    intro p hp i hi
    rw [r23]
    exact wsep p ((X p).symm.trans hp) i hi
  have ACall : FastCallCode a := by
    intro j
    have A := T _ (cc j).2
    exact ⟨A.1.trans (cc j).1,A.2⟩
  have AKernel : FastKernelCode a := by
    intro j
    have A := T _ (kc j).2
    exact ⟨A.1.trans (kc j).1,A.2⟩
  have ASetup : FallbackSetupCode a := ⟨S _ _ fc.ret,S _ _ fc.guard,S _ _ fc.fp,S _ _ fc.ptr⟩
  have ALoop : FallbackLoopCode a := ⟨S _ _ lc.body,S _ _ lc.advance,S _ _ lc.range,S _ _ lc.minimum,S _ _ lc.jump⟩
  have AStack : ∀ p, a.mem.canExec p 4=true → CallerYStackSeparated a p 4 := by
    intro p hp
    unfold CallerYStackSeparated
    rw [sp]
    exact stackSep p ((X p).symm.trans hp)
  have AOut : ∀ p, a.mem.canExec p 4=true → ∀ i<4,
      12*width.val≤(p+BitVec.ofNat 64 i-callerRowOutput a).toNat := by
    intro p hp i hi
    rw [output]
    exact outSep p ((X p).symm.trans hp) i hi
  apply Core.Reach.trans (caller_row_geometry_reach s m H.preparation.geometry hr gc gsep)
  intro t ht
  change t=a at ht
  subst t
  exact fast_caller_before_w_reach width height y src m a H0 V.1 V.2 hw (status.trans hr)
    AW AWS (S _ _ yc) (S _ _ mc) ACall AKernel ASetup ALoop AStack AOut

#print axioms fast_caller_before_geometry_reach
end StereoApprox.Canonical
