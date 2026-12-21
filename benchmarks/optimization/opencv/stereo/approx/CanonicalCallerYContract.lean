import CanonicalCallerYCompose
import CanonicalCallerReturn
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Memory separation from the two stack slots written before the call. -/
def CallerYStackSeparated (s : State) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i<n, 8≤(p+BitVec.ofNat 64 i-(s.sp+88#64)).toNat ∧
    16≤(p+BitVec.ofNat 64 i-(s.sp+128#64)).toNat

/-- The earlier row cut supplies X/W arrays and output geometry. Y and the
actual call PC are established by execution from that cut. -/
structure CallerBeforeY (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State) : Prop where
  pc : s.pc=0x1028cd0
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
  w : ∀ j<width.val, s.mem.read32 (s.regs.read 23+BitVec.ofNat 64 (4*j))=
    fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)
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

private theorem mode_mono (s : State) : Typed.MemMono s.mem (callerModeMemory s) := by
  unfold callerModeMemory Memory.write128
  exact Typed.MemMono.trans
    (Typed.memMono_writeSized s.mem .X64 (s.sp+88#64) (s.regs.read 2))
    (Typed.MemMono.trans (Typed.memMono_writeSized _ .X64 _ _) (Typed.memMono_writeSized _ .X64 _ _))

private theorem read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

theorem caller_y_mode_mono (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeY width height y src m s) :
    Typed.MemMono s.mem (callerYModeEntry s).mem := by
  let a := execWords callerYSetupWords s
  let t := callerYModeEntry s
  change Typed.MemMono s.mem t.mem
  have Y := caller_y_setup s height y H.pc H.aligned H.strideRead H.baseRead H.rowIndex H.heightReg H.negHalf
  obtain ⟨_,_,am,_,ap⟩ := Y
  have L := caller_y_setup_liveouts s H.aligned H.strideRead H.baseRead
  obtain ⟨asp,ag,_⟩ := L
  have aa : a.spAligned=true := by unfold State.spAligned; rw [asp]; exact H.aligned
  have aw0 : a.mem.canWrite (a.sp+88#64) 8=true := by rw [am,asp]; exact H.outSlot
  have aw1 : a.mem.canWrite (a.sp+128#64) 16=true := by rw [am,asp]; exact H.ySlot
  have md : (a.regs.read 26).truncate 32=0#32 := by rw [ag 26 (by decide) (by decide) (by decide)]; exact H.mode
  have M := caller_fp64_mode a ap md aa aw0 aw1
  have TM : t.mem=callerModeMemory a := M.2.1
  rw [TM,← am]
  exact mode_mono a


theorem caller_y_derives_kernel_contract (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (H : CallerBeforeY width height y src m s) :
    FastCallerInputs width height y src m (callerYModeEntry s) := by
  let a := execWords callerYSetupWords s
  let t := callerYModeEntry s
  have E := caller_y_mode_exact s height y H.pc H.aligned H.strideRead H.baseRead
    H.outSlot H.ySlot H.rowIndex H.heightReg H.negHalf H.mode
  obtain ⟨pc,st,sp,out,cy,_,_,g,_,frame⟩ := E
  have mm := caller_y_mode_mono width height y src m s H
  have R (p : BitVec 64) (n : Nat) : s.mem.canRead p n=true → t.mem.canRead p n=true :=
    mono_read mm p n
  have W (p : BitVec 64) (n : Nat) : t.mem.canWrite p n=s.mem.canWrite p n :=
    mono_write mm p n
  have r19 := g 19 (by decide) (by decide) (by decide)
  have r23 := g 23 (by decide) (by decide) (by decide)
  have r3 := g 3 (by decide) (by decide) (by decide)
  refine ⟨pc,?_,?_,?_,?_,cy,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold State.spAligned; rw [sp]; exact H.aligned
  · rw [sp]; exact R _ _ H.targetRead
  · rw [sp,read64_frame t.mem s.mem _ (fun i hi => frame _ (H.targetSep i hi).1 (H.targetSep i hi).2)]
    exact H.target
  · rw [r3]; exact H.count
  · intro j hj
    rw [r19,read32_preserved t.mem s.mem _ (fun i hi => frame _ (H.coordsSep 19 (Or.inl rfl) j hj i hi).1 (H.coordsSep 19 (Or.inl rfl) j hj i hi).2)]
    exact H.x j hj
  · intro j hj
    rw [r23,read32_preserved t.mem s.mem _ (fun i hi => frame _ (H.coordsSep 23 (Or.inr rfl) j hj i hi).1 (H.coordsSep 23 (Or.inr rfl) j hj i hi).2)]
    exact H.w j hj
  · intro j hj; rw [r19]; exact R _ _ (H.rx j hj)
  · intro j hj; rw [r23]; exact R _ _ (H.rw j hj)
  · intro j hj; rw [out,W]; exact H.out j hj
  · intro j hj; rw [r19]; exact R _ _ (H.scalarReadX j hj)
  · intro j hj; rw [r23]; exact R _ _ (H.scalarReadW j hj)
  · intro j hj; rw [out,W]; exact H.scalarOutPair j hj
  · intro j hj; rw [out,W]; exact H.scalarOutZ j hj
  · intro r hr j hj k hk i hi
    rw [g r (by rcases hr with h|h <;> rw [h] <;> decide)
      (by rcases hr with h|h <;> rw [h] <;> decide) (by rcases hr with h|h <;> rw [h] <;> decide),out]
    exact H.separate r hr j hj k hk i hi
  · intro r hr j hj k hk i hi
    rw [g r (by rcases hr with h|h <;> rw [h] <;> decide)
      (by rcases hr with h|h <;> rw [h] <;> decide) (by rcases hr with h|h <;> rw [h] <;> decide),out]
    exact H.vectorSeparate r hr j hj k hk i hi

#print axioms caller_y_derives_kernel_contract
end StereoApprox.Canonical
