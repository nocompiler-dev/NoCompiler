import CanonicalMeasuredBeforeW
import CanonicalCallerWPreparationFetch
import CanonicalCallerBeforeYFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem fast_caller_before_w_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeW width height y src m s) (F : CallerBeforeYFallback width m src s)
    (P : WFallbackPreserved width s)
    (hw : 0<width.val) (hr : s.status=.Running)
    (wc : WPreparationCode s) (wsep : WPreparationSeparated width.val s)
    (yc : ReferenceSliceCode s 0x1028cd0 callerYSetupWords)
    (mc : ReferenceSliceCode s 0x1028ce8 callerModeWords)
    (cc : FastCallCode s) (kc : FastKernelCode s)
    (fc : FallbackSetupCode s) (lc : FallbackLoopCode s)
    (stackSep : ∀ p, s.mem.canExec p 4=true → CallerYStackSeparated s p 4)
    (outSep : ∀ p, s.mem.canExec p 4=true → ∀ i<4,
      12*width.val≤(p+BitVec.ofNat 64 i-callerRowOutput s).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN fallbackStep width.val (callerFallbackEntry
        (fastKernelReturn width.val (execWords callerCallWords (callerYModeEntry (wPreparation width.val s)))))) s := by
  let a := wPreparation width.val s
  have H0 := w_derives_y_contract width height y src m s H hw
  have F0 := w_derives_y_fallback width height y src m s H F P hw
  have E := w_preparation_exact width m src s H.preparation hw
  have M := w_preparation_mono s width.val
  have O := w_output_geometry width height y src m s H hw
  have L := w_preparation_live s width.val
  have sp : a.sp=s.sp := congrArg (fun x => x.1) L
  have X (p : BitVec 64) := Adequacy.canExec_congr (m:=s.mem) (m':=a.mem) M.1 p 4
  have T (p : BitVec 64) (h : s.mem.canExec p 4=true) :
      a.mem.read32 p=s.mem.read32 p ∧ a.mem.canExec p 4=true :=
    ⟨read32_preserved _ _ _ (fun i hi => E.2.1 _ (wsep p h i hi)),(X p).trans h⟩
  have S (addr : BitVec 64) (ws : List (BitVec 32)) (code : ReferenceSliceCode s addr ws) :
      ReferenceSliceCode a addr ws := by
    intro j
    have A := T _ (code j).2
    exact ⟨A.1.trans (code j).1,A.2⟩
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
    rw [O]
    exact outSep p ((X p).symm.trans hp) i hi
  apply Core.Reach.trans (w_preparation_reach width m src s H.preparation hw hr wc wsep)
  intro t ht
  change t=a at ht
  subst t
  exact fast_caller_before_y_reach width height y src m a H0 F0 hw (E.2.2.2.trans hr)
    (S _ _ yc) (S _ _ mc) ACall AKernel ASetup ALoop AStack AOut

#print axioms fast_caller_before_w_reach
end StereoApprox.Canonical
