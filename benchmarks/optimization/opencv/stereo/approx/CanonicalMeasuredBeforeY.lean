import CanonicalCallerYFallbackContract
import CanonicalCompose

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Exact row equivalence starting before specialized Y/output setup.
The specialized caller contracts are derived from prepared arrays and
row geometry, and the output frame accounts for its two stack writes. -/
theorem measured_row_before_y_exact (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536) (g n : Nat) (s t : State)
    (hw : 0<width.val) (hy : y.val<height.val) (hs : 2*g+n=width.val)
    (pc : s.pc=0x158158#64) (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (C : ReferenceRowConstants s width height y m)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true)
    (scalar : ¬referenceUsesVector s → ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (vector : referenceUsesVector s → 0<g ∧ ReferenceVectorEntryMemory s src g ∧
      ScalarTailMemory s src g n (s.regs.read 27) ∧
      (∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat) ∧
      (∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(s.sp+144#64)).toNat))
    (K : CallerBeforeY width height y src m t)
    (F : CallerBeforeYFallback width m src t) :
    let a := referenceRowRun s width.val g n
    let b := runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords (callerYModeEntry t))))
    (∀ j<3*width.val, a.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j))=
      b.mem.read32 (callerRowOutput t+BitVec.ofNat 64 (4*j))) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → a.mem.read8 p=s.mem.read8 p) ∧
    (∀ p, 12*width.val≤(p-callerRowOutput t).toNat →
      8≤(p-(t.sp+88#64)).toNat → 16≤(p-(t.sp+128#64)).toNat →
      b.mem.read8 p=t.mem.read8 p) ∧
    a.pc=0x15826c#64 ∧ b.pc=0x1028b64#64 := by
  let u := callerYModeEntry t
  have E := caller_y_mode_exact t height y K.pc K.aligned K.strideRead K.baseRead
    K.outSlot K.ySlot K.rowIndex K.heightReg K.negHalf K.mode
  obtain ⟨_,_,_,out,_,_,_,_,_,frame⟩ := E
  have U := caller_y_derives_kernel_contract width height y src m t K
  have V := caller_y_derives_fallback_contract width height y src m t K F
  have A := reference_row_from_dispatch width height y m src g n s hw hs pc hwidth C hr1 hr2 scalar vector
  have B := fast_caller_row_from_entry width height y src m u U hw V.1 V.2
  refine ⟨?_,A.2.1,?_,A.2.2,B.2.2⟩
  · intro j hj
    rw [A.1 j hj,← out,B.1 j hj]
    exact final_word_exact width height y m src hy j hj (by have := width.isLt; omega)
  · intro p hp h0 h1
    exact (B.2.1 p (by rw [out]; exact hp)).trans (frame p h0 h1)

#print axioms measured_row_before_y_exact
end StereoApprox.Canonical
