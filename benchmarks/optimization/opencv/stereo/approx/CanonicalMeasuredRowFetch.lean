import CanonicalReferenceRowFetch
import CanonicalCallerRowFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Exact equality of the reached output words of both measured row pipelines,
from their stated initial caller contracts. -/
theorem measured_caller_row_hardware_exact (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536) (g n : Nat) (s t : Arm64.State)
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
    (K : FastCallerInputs width height y src m t)
    (F : FallbackInitialData width height y m src t) (P : FallbackProtected width t)
    (sr : s.status=.Running) (tr : t.status=.Running)
    (dispatchCode : ReferenceDispatchCode s) (projectionCode : ReferenceProjectionCode s)
    (outSep : ReferenceProjectionSeparated s width.val) (scratchSep : ReferenceProjectionScratchSeparated s)
    (callCode : FastCallCode t) (kernelCode : FastKernelCode t) (kernelSep : FastKernelSeparated width.val t)
    (setupCode : FallbackSetupCode t) (loopCode : FallbackLoopCode t)
    (postSep : CallerPostCodeSeparated width.val t) :
    ∃ a b : Arm64.State,
      Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun u => u=a) s ∧
      Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun u => u=b) t ∧
      (∀ j<3*width.val, a.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j))=
        b.mem.read32 (t.regs.read 2+BitVec.ofNat 64 (4*j))) ∧
      (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
        48≤(p-(s.sp+144#64)).toNat → a.mem.read8 p=s.mem.read8 p) ∧
      (∀ p, 12*width.val≤(p-t.regs.read 2).toNat → b.mem.read8 p=t.mem.read8 p) ∧
      a.pc=0x15826c#64 ∧ b.pc=0x1028b64#64 := by
  let a := referenceRowRun s width.val g n
  let b := runN fallbackStep width.val (callerFallbackEntry
    (fastKernelReturn width.val (execWords callerCallWords t)))
  have RA := reference_row_hardware_reach width height y m src g n s hw hs pc hwidth C hr1 hr2
    scalar vector sr dispatchCode projectionCode outSep scratchSep
  have RB := fast_caller_row_hardware_reach width height y src m t K hw F P tr
    callCode kernelCode kernelSep setupCode loopCode postSep
  have A := reference_row_from_dispatch width height y m src g n s hw hs pc hwidth C hr1 hr2 scalar vector
  have B := fast_caller_row_from_entry width height y src m t K hw F P
  refine ⟨a,b,RA,RB,?_,A.2.1,B.2.1,A.2.2,B.2.2⟩
  intro j hj
  rw [A.1 j hj,B.1 j hj]
  exact final_word_exact width height y m src hy j hj (by have := width.isLt; omega)

#print axioms measured_caller_row_hardware_exact
end StereoApprox.Canonical
