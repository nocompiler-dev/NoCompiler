import CanonicalCallerYFallbackContract
import CanonicalCallerYReach
import CanonicalCallerRowFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Code remains unchanged by the two stack writes. Output separation is
stated against the computed row base, before x2 is established. -/
theorem fast_caller_before_y_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeY width height y src m s) (F : CallerBeforeYFallback width m src s)
    (hw : 0<width.val) (hr : s.status=.Running)
    (yc : ReferenceSliceCode s 0x1028cd0 callerYSetupWords)
    (mc : ReferenceSliceCode s 0x1028ce8 callerModeWords)
    (cc : FastCallCode s) (kc : FastKernelCode s)
    (fc : FallbackSetupCode s) (lc : FallbackLoopCode s)
    (stackSep : ∀ p, s.mem.canExec p 4=true → CallerYStackSeparated s p 4)
    (outSep : ∀ p, s.mem.canExec p 4=true → ∀ i<4,
      12*width.val≤(p+BitVec.ofNat 64 i-callerRowOutput s).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN fallbackStep width.val (callerFallbackEntry
        (fastKernelReturn width.val (execWords callerCallWords (callerYModeEntry s))))) s := by
  let a := callerYModeEntry s
  have E := caller_y_mode_exact s height y H.pc H.aligned H.strideRead H.baseRead
    H.outSlot H.ySlot H.rowIndex H.heightReg H.negHalf H.mode
  obtain ⟨_,status,_,out,_,_,_,_,_,frame⟩ := E
  have M := caller_y_mode_mono width height y src m s H
  have K := caller_y_derives_kernel_contract width height y src m s H
  have V := caller_y_derives_fallback_contract width height y src m s H F
  have T (p : BitVec 64) (h : s.mem.canExec p 4=true) :
      a.mem.read32 p=s.mem.read32 p ∧ a.mem.canExec p 4=true := by
    have sep := stackSep p h
    exact ⟨read32_preserved _ _ _ (fun i hi => frame _ (sep i hi).1 (sep i hi).2),
      (Adequacy.canExec_congr (m:=s.mem) (m':=a.mem) M.1 p 4).trans h⟩
  have S (base : BitVec 64) (ws : List (BitVec 32)) (code : FallbackSliceCode s base ws) :
      FallbackSliceCode a base ws := by
    intro j
    have P := T _ (code j).2
    exact ⟨P.1.trans (code j).1,P.2⟩
  have AC : FastCallCode a := by
    intro j
    have P := T _ (cc j).2
    exact ⟨P.1.trans (cc j).1,P.2⟩
  have AK : FastKernelCode a := by
    intro j
    have P := T _ (kc j).2
    exact ⟨P.1.trans (kc j).1,P.2⟩
  have AF : FallbackSetupCode a := ⟨S _ _ fc.ret,S _ _ fc.guard,S _ _ fc.fp,S _ _ fc.ptr⟩
  have AL : FallbackLoopCode a := ⟨S _ _ lc.body,S _ _ lc.advance,S _ _ lc.range,S _ _ lc.minimum,S _ _ lc.jump⟩
  have KS : FastKernelSeparated width.val a := by
    intro j i hi
    rw [out]
    exact outSep _ (kc j).2 i hi
  have AS (base : BitVec 64) (ws : List (BitVec 32)) (code : FallbackSliceCode s base ws) :
      CallerSliceSeparated width.val a base ws := by
    intro j i hi
    rw [out]
    exact outSep _ (code j).2 i hi
  have PS : CallerPostCodeSeparated width.val a := by
    refine ⟨AS _ _ fc.ret,AS _ _ fc.guard,AS _ _ fc.fp,AS _ _ fc.ptr,?_⟩
    intro j i hi
    rw [out]
    have HJ : j.val<19 ∨ 19≤j.val ∧ j.val<23 ∨ 23≤j.val ∧ j.val<27 ∨ 27≤j.val ∧ j.val<30 ∨ j.val=30 := by omega
    rcases HJ with h|h|h|h|h
    · exact outSep _ (lc.body ⟨j.val,by simpa [callerFallbackWords] using h⟩).2 i hi
    · let k : Fin fallbackAdvanceWords.length := ⟨j.val-19,by have := h.1; have := h.2; change j.val-19<4; omega⟩
      have E : 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)=0x1028f30#64+BitVec.ofNat 64 (4*k.val) := by
        have J : j.val=19+k.val := by change j.val=19+(j.val-19); omega
        rw [J,Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      rw [E]; exact outSep _ (lc.advance k).2 i hi
    · let k : Fin fallbackRangeWords.length := ⟨j.val-23,by have := h.1; have := h.2; change j.val-23<4; omega⟩
      have E : 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)=0x1028f40#64+BitVec.ofNat 64 (4*k.val) := by
        have J : j.val=23+k.val := by change j.val=23+(j.val-23); omega
        rw [J,Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      rw [E]; exact outSep _ (lc.range k).2 i hi
    · let k : Fin fallbackMinWords.length := ⟨j.val-27,by have := h.1; have := h.2; change j.val-27<3; omega⟩
      have E : 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)=0x1028f50#64+BitVec.ofNat 64 (4*k.val) := by
        have J : j.val=27+k.val := by change j.val=27+(j.val-27); omega
        rw [J,Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      rw [E]; exact outSep _ (lc.minimum k).2 i hi
    · rw [h]
      exact outSep _ (lc.jump ⟨0,by decide⟩).2 i hi
  have sep : CallerModeCodeSeparated s := by
    intro j i hi
    exact stackSep _ (mc ⟨j.val,by simpa [callerModeWords] using j.isLt⟩).2 i hi
  have R := caller_y_mode_reach s height y H.pc hr H.aligned H.strideRead H.baseRead
    H.outSlot H.ySlot H.rowIndex H.heightReg H.negHalf yc mc sep
  apply Core.Reach.trans R
  intro t ht
  change t=a at ht
  subst t
  exact fast_caller_row_hardware_reach width height y src m a K hw V.1 V.2
    (status.trans hr) AC AK KS AF AL PS

#print axioms fast_caller_before_y_reach
end StereoApprox.Canonical
