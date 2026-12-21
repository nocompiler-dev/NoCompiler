import CanonicalCallerWContract
import CanonicalCallerYFallbackContract

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure WFallbackPreserved (width : Fin 2593) (s : State) : Prop where
  widthField : ∀ i<4, 4*width.val≤(s.regs.read 22+12#64+BitVec.ofNat 64 i-s.regs.read 23).toNat
  minimum : ∀ i<8, 4*width.val≤(s.regs.read 29+(-56#64)+BitVec.ofNat 64 i-s.regs.read 23).toNat

private theorem w_fallback_read64 (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

/-- The denominator preparation cannot change the fallback's source,
minimum, geometry or protected-region obligations. -/
theorem w_derives_y_fallback (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeW width height y src m s) (F : CallerBeforeYFallback width m src s)
    (P : WFallbackPreserved width s) (positive : 0<width.val) :
    CallerBeforeYFallback width m src (wPreparation width.val s) := by
  let t := wPreparation width.val s
  have A := w_preparation_exact width m src s H.preparation positive
  obtain ⟨values,frame,pc,status⟩ := A
  have L := w_preparation_live s width.val
  change wLive t=wLive s at L
  simp only [wLive,Prod.mk.injEq] at L
  obtain ⟨sp,r3,r8,r19,r21,r22,r23,r25,r26,r28,r29,v8,v13,v14,_,_,_,_,_,_⟩ := L
  have M := w_preparation_mono s width.val
  have R (p : BitVec 64) (n : Nat) : s.mem.canRead p n=true → t.mem.canRead p n=true := mono_read M p n
  have W (p : BitVec 64) (n : Nat) : t.mem.canWrite p n=s.mem.canWrite p n := mono_write M p n
  have S (off : Nat) (h : off=96 ∨ off=104) :
      t.mem.read64 (s.sp+BitVec.ofNat 64 off)=s.mem.read64 (s.sp+BitVec.ofNat 64 off) :=
    w_fallback_read64 _ _ _ (fun i hi => frame _ (H.stackPreserve off (Or.inr h) i hi))
  have T (off : Nat) (h : off=112 ∨ off=120) :
      t.mem.read64 (s.sp+BitVec.ofNat 64 off)=s.mem.read64 (s.sp+BitVec.ofNat 64 off) :=
    w_fallback_read64 _ _ _ (fun i hi => frame _ (H.preparation.stackSeparate off h i hi))
  have output : callerRowOutput t=callerRowOutput s := by
    unfold callerRowOutput
    rw [sp,r28,S 104 (by decide),S 96 (by decide)]
  have source : callerRowSource t=callerRowSource s := by
    unfold callerRowSource
    rw [sp,r28,T 112 (by decide),T 120 (by decide)]
  have wc : t.mem.read32 (t.regs.read 22+12#64)=s.mem.read32 (s.regs.read 22+12#64) := by
    rw [r22]; exact read32_preserved _ _ _ (fun i hi => frame _ (P.widthField i hi))
  refine ⟨?_,wc.trans F.widthValue,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r22]; exact R _ _ F.widthRead
  · rw [wc]; exact F.positive
  · rw [r29]; exact R _ _ F.minRead
  · rw [r29,w_fallback_read64 _ _ _ (fun i hi => frame _ (P.minimum i hi))]; exact F.minValue
  · rw [sp]; exact R _ _ F.yRead
  · rw [sp]; exact R _ _ F.outRead
  · rw [sp]; exact R _ _ F.sourceStepRead
  · rw [sp]; exact R _ _ F.sourceBaseRead
  · change (t.readVReg128 13).truncate 64=_
    rw [v13]; exact F.cap
  · change (t.readVReg128 14).truncate 64=_
    rw [v14]; exact F.one
  · rw [r21]; exact F.z
  · rw [r25]; exact F.sentinel
  · intro j hj
    rw [source]
    let p := callerRowSource s+BitVec.ofNat 64 (2*j)
    have Q (i : Nat) (hi : i<2) : t.mem.read8 (p+BitVec.ofNat 64 i)=s.mem.read8 (p+BitVec.ofNat 64 i) :=
      frame _ (H.preparation.separate j hj i hi)
    have D : t.mem.read16 p=s.mem.read16 p := by
      unfold Memory.read16
      rw [Q 0 (by decide),Q 1 (by decide)]
    change (t.mem.read16 p).signExtend 64=_
    rw [D]; exact F.source j hj
  · intro j hj; rw [source]; exact R _ _ (F.sourceRead j hj)
  · intro j hj; unfold CallerYStackSeparated; rw [source,sp]; exact F.sourceSep j hj
  · unfold CallerYStackSeparated; rw [r22,sp]; exact F.widthSep
  · unfold CallerYStackSeparated; rw [r29,sp]; exact F.minSep
  · intro i hi; rw [sp,output]; exact F.stackProtect i hi
  · intro i hi; rw [r29,output]; exact F.minProtect i hi
  · intro i hi; rw [r22,output]; exact F.widthProtect i hi
  · intro j hj i hi; rw [source,output]; exact F.sourceProtect j hj i hi
  · intro j hj i hi; rw [r19,output]; exact F.coordProtect j hj i hi
  · intro j hj k hk i hi; rw [source,output]; exact F.separateSource j hj k hk i hi

#print axioms w_derives_y_fallback
end StereoApprox.Canonical
