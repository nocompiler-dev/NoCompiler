import CanonicalCallerWMemory
import CanonicalCallerYContract

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure CallerBeforeW (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State) : Prop where
  preparation : WPreparationInput width m src s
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
  out : ∀ j<width.val/4, s.mem.canWrite (callerRowOutput s+BitVec.ofNat 64 (48*j)) 48=true
  scalarReadX : ∀ j<width.val, s.mem.canRead (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true
  scalarReadW : ∀ j<width.val, s.mem.canRead (s.regs.read 23+BitVec.ofNat 64 (4*j)) 4=true
  scalarOutPair : ∀ j<width.val, s.mem.canWrite (callerRowOutput s+BitVec.ofNat 64 (12*j)) 8=true
  scalarOutZ : ∀ j<width.val, s.mem.canWrite (callerRowOutput s+BitVec.ofNat 64 (12*j+8)) 4=true
  separate : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val, ∀ k<width.val, ∀ i<4,
    12 ≤ (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (callerRowOutput s+BitVec.ofNat 64 (12*k))).toNat
  vectorSeparate : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val/4, ∀ k<width.val/4, ∀ i<16,
    48 ≤ (s.regs.read r+BitVec.ofNat 64 (16*j)+BitVec.ofNat 64 i-
      (callerRowOutput s+BitVec.ofNat 64 (48*k))).toNat
  stackPreserve : ∀ off : Nat, off=80 ∨ off=96 ∨ off=104 → ∀ i<8,
    4*width.val≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-s.regs.read 23).toNat
  xPreserve : ∀ j<width.val, ∀ i<4,
    4*width.val≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-s.regs.read 23).toNat

private theorem w_read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

/-- All pre-Y obligations follow from the measured W preparation entry,
including the X array and both output geometry slots. -/
theorem w_derives_y_contract (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeW width height y src m s) (positive : 0<width.val) :
    CallerBeforeY width height y src m (wPreparation width.val s) := by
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
  have S (off : Nat) (h : off=80 ∨ off=96 ∨ off=104) :
      t.mem.read64 (s.sp+BitVec.ofNat 64 off)=s.mem.read64 (s.sp+BitVec.ofNat 64 off) :=
    w_read64_frame _ _ _ (fun i hi => frame _ (H.stackPreserve off h i hi))
  have output : callerRowOutput t=callerRowOutput s := by
    unfold callerRowOutput
    rw [sp,r28,S 104 (by decide),S 96 (by decide)]
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold State.spAligned; rw [sp]; exact H.aligned
  · rw [sp]; exact R _ _ H.strideRead
  · rw [sp]; exact R _ _ H.baseRead
  · rw [sp,W]; exact H.outSlot
  · rw [sp,W]; exact H.ySlot
  · rw [r28]; exact H.rowIndex
  · rw [r8]; exact H.heightReg
  · change (t.readVReg128 8).truncate 32=_
    rw [v8]; exact H.negHalf
  · rw [r26]; exact H.mode
  · unfold CallerYStackSeparated; rw [sp]; exact H.targetSep
  · intro r hr j hj
    rcases hr with rfl|rfl
    · unfold CallerYStackSeparated; rw [r19,sp]; exact H.coordsSep 19 (Or.inl rfl) j hj
    · unfold CallerYStackSeparated; rw [r23,sp]; exact H.coordsSep 23 (Or.inr rfl) j hj
  · rw [sp]; exact R _ _ H.targetRead
  · rw [sp,S 80 (by decide)]; exact H.target
  · rw [r3]; exact H.count
  · intro j hj
    rw [r19,read32_preserved t.mem s.mem _ (fun i hi => frame _ (H.xPreserve j hj i hi))]
    exact H.x j hj
  · intro j hj; rw [r23]; exact values j hj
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

#print axioms w_derives_y_contract
end StereoApprox.Canonical
