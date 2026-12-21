import CanonicalCallerWFallbackContract
import CanonicalMeasuredBeforeY

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem w_output_geometry (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (K : CallerBeforeW width height y src m s) (hw : 0<width.val) :
    callerRowOutput (wPreparation width.val s)=callerRowOutput s := by
  let t := wPreparation width.val s
  have A := w_preparation_exact width m src s K.preparation hw
  have L := w_preparation_live s width.val
  change wLive t=wLive s at L
  simp only [wLive,Prod.mk.injEq] at L
  obtain ⟨sp,_,_,_,_,_,_,_,_,r28,_,_,_,_,_,_,_,_,_,_⟩ := L
  have R (off : Nat) (h : off=96 ∨ off=104) :
      t.mem.read64 (s.sp+BitVec.ofNat 64 off)=s.mem.read64 (s.sp+BitVec.ofNat 64 off) := by
    have B (i : Nat) (hi : i<8) : t.mem.read8 (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i)=
        s.mem.read8 (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i) :=
      A.2.1 _ (K.stackPreserve off (Or.inr h) i hi)
    unfold Memory.read64
    rw [B 0 (by decide),B 1 (by decide),B 2 (by decide),B 3 (by decide),
      B 4 (by decide),B 5 (by decide),B 6 (by decide),B 7 (by decide)]
  unfold callerRowOutput
  rw [sp,r28,R 104 (by decide),R 96 (by decide)]

theorem measured_row_before_w_exact (width height : Fin 2593) (y : Fin 2592)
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
    (K : CallerBeforeW width height y src m t)
    (F : CallerBeforeYFallback width m src t) (P : WFallbackPreserved width t) :
    let a := referenceRowRun s width.val g n
    let b := runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords (callerYModeEntry (wPreparation width.val t)))))
    (∀ j<3*width.val, a.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j))=
      b.mem.read32 (callerRowOutput t+BitVec.ofNat 64 (4*j))) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → a.mem.read8 p=s.mem.read8 p) ∧
    (∀ p, 12*width.val≤(p-callerRowOutput t).toNat →
      8≤(p-(t.sp+88#64)).toNat → 16≤(p-(t.sp+128#64)).toNat →
      4*width.val≤(p-t.regs.read 23).toNat →
      b.mem.read8 p=t.mem.read8 p) ∧
    a.pc=0x15826c#64 ∧ b.pc=0x1028b64#64 := by
  let u := wPreparation width.val t
  have U := w_derives_y_contract width height y src m t K hw
  have V := w_derives_y_fallback width height y src m t K F P hw
  have A := measured_row_before_y_exact width height y m src g n s u hw hy hs pc hwidth C hr1 hr2 scalar vector U V
  have E := w_preparation_exact width m src t K.preparation hw
  have O := w_output_geometry width height y src m t K hw
  have L := w_preparation_live t width.val
  change wLive u=wLive t at L
  have SP : u.sp=t.sp := congrArg (fun x => x.1) L
  refine ⟨?_,A.2.1,?_,A.2.2.2.1,A.2.2.2.2⟩
  · intro j hj
    have B := A.1 j hj
    rw [O] at B
    exact B
  · intro p hp h0 h1 hw
    exact (A.2.2.1 p (by rw [O]; exact hp) (by rw [SP]; exact h0) (by rw [SP]; exact h1)).trans
      (E.2.1 p hw)

#print axioms measured_row_before_w_exact
end StereoApprox.Canonical
