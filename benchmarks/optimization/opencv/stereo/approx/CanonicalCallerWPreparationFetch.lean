import CanonicalCallerWSetupFetch
import CanonicalCallerWDispatchFetch
import CanonicalCallerWFetch
import CanonicalCallerWVectorFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure WPreparationCode (s : State) : Prop where
  dispatch : ReferenceSliceCode s 0x1028ba0 callerWDispatchWords
  small : ReferenceSliceCode s 0x1028bac callerWSmallWords
  vectorLoad : ReferenceSliceCode s 0x1028bc0 [0xa9472beb]
  vectorGeometry : ReferenceSliceCode s 0x1028bc4 [0x9b1c296b,0x927d6d2a,0x9100216b]
  vectorSuffix : ReferenceSliceCode s 0x1028bd0 (callerWVectorSetupWords.drop 4)
  vectorLoop : WVectorCode s
  vectorTail : ReferenceSliceCode s 0x1028c70 callerVectorTailWords
  scalarLoad : ReferenceSliceCode s 0x1028c78 [0xa94733eb]
  scalarRest : ReferenceSliceCode s 0x1028c7c (callerScalarSetupWords.drop 1)
  scalarLoop : WCode s

theorem w_preparation_small_reach (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : State) (H : WPreparationInput width m src s) (positive : 0<width.val)
    (small : width.val<8) (hr : s.status=.Running) (code : WPreparationCode s)
    (sep : ∀ k<width.val, ∀ j : Fin 12, ∀ i<4, 4≤
      (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
        (s.regs.read 23+BitVec.ofNat 64 (4*k))).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=wPreparation width.val s) s := by
  let d := execWords callerWDispatchWords s
  let a := execWords callerWSmallWords d
  let b := execWords callerScalarSetupWords a
  have D := w_dispatch_frame s H.pc
  have DP : d.pc=0x1028bac := by
    rw [D.2.2.2.2.2.2,H.widthReg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
    exact ite_eq_right (by omega)
  have C := w_prepare_small_cut s d a rfl rfl width m src H small
  obtain ⟨ain,am,ar,r23,r10⟩ := C
  have B := w_scalar_setup_exact m src width.val a ain
  obtain ⟨head,bm,br,base⟩ := B
  have O : wBase b=s.regs.read 23 := by rw [base,r23,r10]; bv_omega
  have n : width.val=width.val-1+1 := by omega
  have K : WLoopHead m src (width.val-1+1) b := by rw [← n]; exact head
  have CS : WCode b := by
    intro j
    rw [bm,am]
    exact code.scalarLoop j
  have S : WCodeSeparated (width.val-1+1) b := by
    intro k hk j i hi
    change 4≤(_-(wBase b+BitVec.ofNat 64 (4*k))).toNat
    rw [O]
    exact sep k (by omega) j i hi
  have RD := w_dispatch_reach s H.pc hr code.dispatch
  have RA := w_small_reach d DP (D.2.2.1.trans hr)
    (reference_slice_mem s d _ _ D.2.1 code.small)
  have RB2 := w_scalar_setup_reach a ain.pc (ar.trans hr) ain.align ain.stack0 ain.stack1
    (reference_slice_mem s a _ _ am code.scalarLoad)
    (reference_slice_mem s a _ _ am code.scalarRest)
  have RC := w_loop_reach m src (width.val-1) b K (by omega) (br.trans (ar.trans hr)) CS S
  apply Core.Reach.trans RD
  intro t ht
  change t=d at ht
  subst t
  apply Core.Reach.trans RA
  intro t ht
  change t=a at ht
  subst t
  apply Core.Reach.trans RB2
  intro t ht
  change t=b at ht
  subst t
  unfold wPreparation
  rw [ite_eq_left small]
  change Core.Reach _ _ (fun t => t=runN wStep width.val b) b
  rw [n]
  exact RC

#print axioms w_preparation_small_reach
end StereoApprox.Canonical
