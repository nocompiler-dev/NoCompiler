import CanonicalCallerBeforeGeometryFetch
import CanonicalReferenceRowFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem measured_row_before_geometry_hardware_exact (width height : Fin 2593) (y : Fin 2592)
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
    (K : CallerBeforeGeometry width height y src m t)
    (F : CallerBeforeGeometryFallback width m src t) (P : WFallbackPreserved width t)
    (sr : s.status=.Running) (tr : t.status=.Running)
    (dispatchCode : ReferenceDispatchCode s) (projectionCode : ReferenceProjectionCode s)
    (outSep : ReferenceProjectionSeparated s width.val) (scratchSep : ReferenceProjectionScratchSeparated s)
    (gc : CallerGeometryCode t) (gsep : CallerGeometryCodeSeparated t)
    (wc : WPreparationCode t) (wsep : WPreparationSeparated width.val t)
    (yc : ReferenceSliceCode t 0x1028cd0 callerYSetupWords)
    (mc : ReferenceSliceCode t 0x1028ce8 callerModeWords)
    (cc : FastCallCode t) (kc : FastKernelCode t)
    (fc : FallbackSetupCode t) (lc : FallbackLoopCode t)
    (stackSep : ∀ p, t.mem.canExec p 4=true → CallerYStackSeparated t p 4)
    (fastOutSep : ∀ p, t.mem.canExec p 4=true → ∀ i<4,
      12*width.val≤(p+BitVec.ofNat 64 i-geometryOutput t).toNat) :
    let a := referenceRowRun s width.val g n
    let b := runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords (callerYModeEntry (wPreparation width.val (callerGeometryEntry t))))))
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun u => u=a) s ∧
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun u => u=b) t ∧
    (∀ j<3*width.val, a.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j))=
      b.mem.read32 (geometryOutput t+BitVec.ofNat 64 (4*j))) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → a.mem.read8 p=s.mem.read8 p) ∧
    (∀ p, 12*width.val≤(p-geometryOutput t).toNat →
      8≤(p-(t.sp+88#64)).toNat → 16≤(p-(t.sp+128#64)).toNat →
      4*width.val≤(p-t.regs.read 23).toNat →
      16≤(p-(t.sp+112#64)).toNat → 16≤(p-(t.sp+96#64)).toNat →
      b.mem.read8 p=t.mem.read8 p) ∧
    a.pc=0x15826c#64 ∧ b.pc=0x1028b64#64 := by
  let u := callerGeometryEntry t
  have A := reference_row_hardware_reach width height y m src g n s hw hs pc hwidth C hr1 hr2
    scalar vector sr dispatchCode projectionCode outSep scratchSep
  have B := fast_caller_before_geometry_reach width height y src m t K F P hw tr gc gsep
    wc wsep yc mc cc kc fc lc stackSep fastOutSep
  have U := geometry_derives_w_contract width height y src m t K
  have V := geometry_derives_w_fallback width height y src m t K F P
  have E := measured_row_before_w_exact width height y m src g n s u hw hy hs pc hwidth C hr1 hr2 scalar vector U V.1 V.2
  have G := caller_row_geometry_exact t m K.preparation.geometry
  obtain ⟨_,sp,_,_,regs,_,mem,_⟩ := G
  have output := geometry_output_exact t m K.preparation.geometry
  have r23 := regs 23 (by decide) (by decide)
  refine ⟨A,B,?_,E.2.1,?_,E.2.2.2.1,E.2.2.2.2⟩
  · intro j hj
    have J := E.1 j hj
    rw [output] at J
    exact J
  · intro p hp h0 h1 hw gs go
    have Z := E.2.2.1 p (by rw [output]; exact hp) (by rw [sp]; exact h0)
      (by rw [sp]; exact h1) (by rw [r23]; exact hw)
    exact Z.trans ((congrArg (fun m : Memory => m.read8 p) mem).trans (caller_geometry_slots_frame t p gs go))

#print axioms measured_row_before_geometry_hardware_exact
end StereoApprox.Canonical
