import CanonicalCallerYContract
import CanonicalCallerSuffix

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def callerRowSource (s : State) : BitVec 64 :=
  s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28

structure CallerBeforeYFallback (width : Fin 2593) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : State) : Prop where
  widthRead : s.mem.canRead (s.regs.read 22+12#64) 4=true
  widthValue : s.mem.read32 (s.regs.read 22+12#64)=BitVec.ofNat 32 width.val
  positive : (s.mem.read32 (s.regs.read 22+12#64)).slt 1#32=false
  minRead : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true
  minValue : s.mem.read64 (s.regs.read 29+(-56#64))=signedDisparity64 (BitVec.ofNat 16 m.val)
  yRead : s.mem.canRead (s.sp+128#64) 16=true
  outRead : s.mem.canRead (s.sp+88#64) 8=true
  sourceStepRead : s.mem.canRead (s.sp+112#64) 8=true
  sourceBaseRead : s.mem.canRead (s.sp+120#64) 8=true
  cap : s.readVReg64 13=0x3fe4000000000000
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  source : ∀ j<width.val, s.mem.readSized .H16 true
    (callerRowSource s+BitVec.ofNat 64 (2*j))=(BitVec.ofNat 16 (src j).val).signExtend 64
  sourceRead : ∀ j<width.val, s.mem.canRead (callerRowSource s+BitVec.ofNat 64 (2*j)) 2=true
  sourceSep : ∀ j<width.val, CallerYStackSeparated s (callerRowSource s+BitVec.ofNat 64 (2*j)) 2
  widthSep : CallerYStackSeparated s (s.regs.read 22+12#64) 4
  minSep : CallerYStackSeparated s (s.regs.read 29+(-56#64)) 8
  stackProtect : ∀ i<56, 12*width.val≤(s.sp+88#64+BitVec.ofNat 64 i-callerRowOutput s).toNat
  minProtect : ∀ i<8, 12*width.val≤(s.regs.read 29+(-56#64)+BitVec.ofNat 64 i-callerRowOutput s).toNat
  widthProtect : ∀ i<4, 12*width.val≤(s.regs.read 22+12#64+BitVec.ofNat 64 i-callerRowOutput s).toNat
  sourceProtect : ∀ j<width.val, ∀ i<2, 12*width.val≤(callerRowSource s+BitVec.ofNat 64 (2*j)+
    BitVec.ofNat 64 i-callerRowOutput s).toNat
  coordProtect : ∀ j<width.val, ∀ i<4, 12*width.val≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+
    BitVec.ofNat 64 i-callerRowOutput s).toNat
  separateSource : ∀ j<width.val, ∀ k<width.val, ∀ i<2,
    12≤(callerRowSource s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (callerRowOutput s+BitVec.ofNat 64 (12*k))).toNat

private theorem y_read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

private theorem y_stack_source_sep (s : State) (off : Nat) (h : off=112 ∨ off=120) :
    CallerYStackSeparated s (s.sp+BitVec.ofNat 64 off) 8 := by
  intro i hi
  have I : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with h|h <;> rcases I with I|I|I|I|I|I|I|I <;>
    rw [h,I] <;> constructor <;> bv_omega

theorem caller_y_derives_fallback_contract (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeY width height y src m s) (F : CallerBeforeYFallback width m src s) :
    FallbackInitialData width height y m src (callerYModeEntry s) ∧
      FallbackProtected width (callerYModeEntry s) := by
  let t := callerYModeEntry s
  have E := caller_y_mode_exact s height y H.pc H.aligned H.strideRead H.baseRead
    H.outSlot H.ySlot H.rowIndex H.heightReg H.negHalf H.mode
  obtain ⟨pc,st,sp,out,cy,os,ys,g,v,frame⟩ := E
  have K := caller_y_derives_kernel_contract width height y src m s H
  have M := caller_y_mode_mono width height y src m s H
  have R (p : BitVec 64) (n : Nat) : s.mem.canRead p n=true → t.mem.canRead p n=true := mono_read M p n
  have W (p : BitVec 64) (n : Nat) : t.mem.canWrite p n=s.mem.canWrite p n := mono_write M p n
  have B (p : BitVec 64) (n : Nat) (sep : CallerYStackSeparated s p n) :
      ∀ i<n, t.mem.read8 (p+BitVec.ofNat 64 i)=s.mem.read8 (p+BitVec.ofNat 64 i) :=
    fun i hi => frame _ (sep i hi).1 (sep i hi).2
  have r19 := g 19 (by decide) (by decide) (by decide)
  have r21 := g 21 (by decide) (by decide) (by decide)
  have r22 := g 22 (by decide) (by decide) (by decide)
  have r25 := g 25 (by decide) (by decide) (by decide)
  have r28 := g 28 (by decide) (by decide) (by decide)
  have r29 := g 29 (by decide) (by decide) (by decide)
  have s112 : t.mem.read64 (s.sp+112#64)=s.mem.read64 (s.sp+112#64) :=
    y_read64_frame _ _ _ (B _ 8 (y_stack_source_sep s 112 (Or.inl rfl)))
  have s120 : t.mem.read64 (s.sp+120#64)=s.mem.read64 (s.sp+120#64) :=
    y_read64_frame _ _ _ (B _ 8 (y_stack_source_sep s 120 (Or.inr rfl)))
  have sb : t.mem.read64 (t.sp+120#64)+t.mem.read64 (t.sp+112#64)*t.regs.read 28=callerRowSource s := by
    rw [sp,r28,s112,s120]; rfl
  have ob : t.mem.read64 (t.sp+88#64)=callerRowOutput s := by rw [sp]; exact os
  have wc : t.mem.read32 (t.regs.read 22+12#64)=s.mem.read32 (s.regs.read 22+12#64) := by
    rw [r22]; exact read32_preserved _ _ _ (B _ 4 F.widthSep)
  have C : CallerFallbackSetupMemory t := by
    refine ⟨K.aligned,?_,?_,?_,?_,?_,?_⟩
    · rw [r22]; exact R _ _ F.widthRead
    · rw [r29]; exact R _ _ F.minRead
    · rw [sp]; exact R _ _ F.yRead
    · rw [sp]; exact R _ _ F.outRead
    · rw [sp]; exact R _ _ F.sourceStepRead
    · rw [sp]; exact R _ _ F.sourceBaseRead
  refine ⟨⟨C,wc.trans F.widthValue,?_,?_,?_,?_,?_,?_,?_,?_,?_,K.x,K.scalarReadX,?_,?_,?_,?_⟩,
    ⟨ob.trans out.symm,?_,?_,?_,?_,?_⟩⟩
  · rw [wc]; exact F.positive
  · change (t.readVReg128 13).truncate 64=_
    rw [v 13 (by decide) (by decide)]; exact F.cap
  · change (t.readVReg128 14).truncate 64=_
    rw [v 14 (by decide) (by decide)]; exact F.one
  · rw [r21]; exact F.z
  · rw [r25]; exact F.sentinel
  · rw [r29,y_read64_frame _ _ _ (B _ 8 F.minSep)]; exact F.minValue
  · rw [sp]; exact ys
  · intro j hj
    rw [sb]
    let p := callerRowSource s+BitVec.ofNat 64 (2*j)
    have A := B p 2 (F.sourceSep j hj)
    have D : t.mem.read16 p=s.mem.read16 p := by
      unfold Memory.read16
      rw [A 0 (by decide),A 1 (by decide)]
    change (t.mem.read16 p).signExtend 64=_
    rw [D]; exact F.source j hj
  · intro j hj; rw [sb]; exact R _ _ (F.sourceRead j hj)
  · intro j hj; rw [ob,W]; exact H.scalarOutPair j hj
  · intro j hj; rw [ob,W]; exact H.scalarOutZ j hj
  · intro j hj k hk i hi; rw [sb,ob]; exact F.separateSource j hj k hk i hi
  · intro j hj k hk i hi; rw [r19,ob]; exact H.separate 19 (Or.inl rfl) j hj k hk i hi
  · intro i hi; rw [sp,out]; exact F.stackProtect i hi
  · intro i hi; rw [r29,out]; exact F.minProtect i hi
  · intro i hi; rw [r22,out]; exact F.widthProtect i hi
  · intro j hj i hi; rw [sb,out]; exact F.sourceProtect j hj i hi
  · intro j hj i hi; rw [r19,out]; exact F.coordProtect j hj i hi

#print axioms caller_y_derives_fallback_contract
end StereoApprox.Canonical
