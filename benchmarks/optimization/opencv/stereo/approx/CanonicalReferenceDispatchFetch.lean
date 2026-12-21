import CanonicalReferenceInit
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure ReferenceDispatchCode (s : State) : Prop where
  row : ReferenceSliceCode s 0x158158 [0x1e630300]
  q : ReferenceSliceCode s 0x15815c ((standardRowConstantsWords.drop 1).take 8)
  minimum : ReferenceSliceCode s 0x15817c (standardRowConstantsWords.drop 9)
  aliasFirst : ReferenceSliceCode s 0x158188 (standardRowAliasWords.take 4)
  aliasSecond : ReferenceSliceCode s 0x158198 (standardRowAliasWords.drop 4)

private theorem reference_alias_first_fetch (s : State) (pc : s.pc=0x158188)
    (hr : s.status=.Running) (ha : s.spAligned=true) (hp : s.mem.canRead (s.sp+104#64) 8=true)
    (code : ReferenceSliceCode s 0x158188 (standardRowAliasWords.take 4)) :
    FetchTrace (standardRowAliasWords.take 4) s := by
  apply reference_slice_fetch s 0x158188 _ hr code (by decide) (by decide)
  intro j
  have F := reference_alias_prefix_frame s 0xf94037ea 0x8b0a012a 0xeb0a037f 0x54000e42
    9 27 104 (by decide) (by decide) (by decide) ha hp
    ⟨j.val,by simpa [standardRowAliasWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

private theorem reference_alias_second_fetch (s : State) (pc : s.pc=0x158198)
    (hr : s.status=.Running) (ha : s.spAligned=true) (hp : s.mem.canRead (s.sp+88#64) 8=true)
    (code : ReferenceSliceCode s 0x158198 (standardRowAliasWords.drop 4)) :
    FetchTrace (standardRowAliasWords.drop 4) s := by
  apply reference_slice_fetch s 0x158198 _ hr code (by decide) (by decide)
  intro j
  have F := reference_alias_prefix_frame s 0xf9402fea 0x8b0a036a 0xeb0a013f 0x54000dc2
    27 9 88 (by decide) (by decide) (by decide) ha hp
    ⟨j.val,by simpa [standardRowAliasWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

theorem reference_alias_reach (s : State) (pc : s.pc=0x158188)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (hp0 : s.mem.canRead (s.sp+104#64) 8=true) (hp1 : s.mem.canRead (s.sp+88#64) 8=true)
    (code0 : ReferenceSliceCode s 0x158188 (standardRowAliasWords.take 4))
    (code1 : ReferenceSliceCode s 0x158198 (standardRowAliasWords.drop 4)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=referenceAliasDispatch s) s ∧
    (referenceAliasDispatch s).status=s.status := by
  let a := execWords (standardRowAliasWords.take 4) s
  have A := reference_alias_first s pc ha hp0
  have AS : a.status=s.status := reference_alias_check_status s 0xf94037ea 0x8b0a012a 0xeb0a037f 0x54000e42
    9 27 104 456 (by decide) (by decide) (by decide) (by decide) ha hp0
  have R := fetched_trace (standardRowAliasWords.take 4) s (reference_alias_first_fetch s pc hr ha hp0 code0)
  by_cases h : a.pc=0x158198#64
  · have aa : a.spAligned=true := by unfold State.spAligned; rw [A.2.2.1]; exact ha
    have ap : a.mem.canRead (a.sp+88#64) 8=true := by rw [A.2.1,A.2.2.1]; exact hp1
    have S := reference_alias_check_status a 0xf9402fea 0x8b0a036a 0xeb0a013f 0x54000dc2
      27 9 88 440 (by decide) (by decide) (by decide) (by decide) aa ap
    have E : referenceAliasDispatch s=execWords (standardRowAliasWords.drop 4) a := by unfold referenceAliasDispatch; rw [ite_eq_left h]
    refine ⟨?_,(congrArg State.status E).trans (S.trans AS)⟩
    apply Core.Reach.trans R
    intro u hu
    change u=a at hu
    subst u
    rw [E]
    exact fetched_trace _ a (reference_alias_second_fetch a h (AS.trans hr) aa ap
      (reference_slice_mem s a _ _ A.2.1 code1))
  · have E : referenceAliasDispatch s=a := by unfold referenceAliasDispatch; rw [ite_eq_right h]
    rw [E]
    exact ⟨R,AS⟩

private theorem reference_q_fetch (s : State) (pc : s.pc=0x15815c)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (hp : ∀ p∈referenceQPairs, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
      s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true)
    (code : ReferenceSliceCode s 0x15815c ((standardRowConstantsWords.drop 1).take 8)) :
    FetchTrace ((standardRowConstantsWords.drop 1).take 8) s := by
  apply reference_slice_fetch s 0x15815c _ hr code (by decide) (by decide)
  intro j
  have F := reference_q_prefix_frame s ha hp ⟨j.val,by have H := j.isLt; change j.val<8 at H; omega⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

private theorem reference_minimum_fetch (s : State) (pc : s.pc=0x15817c)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (hp : s.mem.canRead (s.sp+192#64) 8=true)
    (code : ReferenceSliceCode s 0x15817c (standardRowConstantsWords.drop 9)) :
    FetchTrace (standardRowConstantsWords.drop 9) s := by
  apply reference_slice_fetch s 0x15817c _ hr code (by decide) (by decide)
  intro j
  have F := reference_minimum_prefix_frame s ha hp ⟨j.val,by simpa [standardRowConstantsWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

theorem reference_constants_reach (s : State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) (pc : s.pc=0x158158)
    (hr : s.status=.Running) (C : ReferenceRowConstants s width height y m)
    (code : ReferenceDispatchCode s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords standardRowConstantsWords s) s ∧
    (execWords standardRowConstantsWords s).status=s.status := by
  let a := execWords [0x1e630300] s
  let b := execWords ((standardRowConstantsWords.drop 1).take 8) a
  let t := execWords (standardRowConstantsWords.drop 9) b
  have A := reference_row_y s y C.yIndex
  have AP : a.pc=0x15815c := by rw [A.2.2.2.2,pc]; decide
  have AR : a.status=s.status := rfl
  have AA : a.spAligned=true := by unfold State.spAligned; rw [A.2.2.2.1]; exact C.aligned
  have AH : ∀ p∈referenceQPairs, a.mem.canRead (a.sp+p.2.2.2) 8=true ∧
      a.mem.canRead (a.sp+p.2.2.2+8#64) 8=true := by
    intro p hp
    rw [A.2.1,A.2.2.2.1]
    exact C.qRead p hp
  have B := reference_q_prefix_frame a AA AH ⟨8,by decide⟩
  have BE : b=execWords (((standardRowConstantsWords.drop 1).take 8).take 8) a := by rfl
  have BM : b.mem=a.mem := (congrArg State.mem BE).trans B.1
  have BS : b.status=a.status := (congrArg State.status BE).trans B.2.1
  have BP : b.pc=0x15817c := (congrArg State.pc BE).trans (B.2.2.trans (by rw [AP]; decide))
  have BF := reference_q_loaded_values a AA AH
  have BSP : b.sp=a.sp := BF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have BA : b.spAligned=true := by unfold State.spAligned; rw [BSP]; exact AA
  have BH : b.mem.canRead (b.sp+192#64) 8=true := by rw [BM,BSP,A.2.1,A.2.2.2.1]; exact C.minimumRead
  have D := reference_minimum_dispatch_live b BA BH
  have X := code.row ⟨0,by decide⟩
  have R := fetched_word s 0x1e630300 (Arm64.decode 0x1e630300).get! (by decide) hr
    (by rw [pc]; decide) (by rw [pc]; exact X.2) (by rw [pc]; exact X.1)
  have RA : Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=a) s :=
    .step trivial ⟨a,R.1⟩ (fun u hu => .done (R.2 u hu))
  have RB := fetched_trace _ a (reference_q_fetch a AP (AR.trans hr) AA AH
    (reference_slice_mem s a _ _ A.2.1 code.q))
  have RC := fetched_trace _ b (reference_minimum_fetch b BP (BS.trans (AR.trans hr)) BA BH
    (reference_slice_mem s b _ _ (BM.trans A.2.1) code.minimum))
  have E : execWords standardRowConstantsWords s=t := by unfold t b a; rw [← exec_append,← exec_append]; rfl
  refine ⟨?_,(congrArg State.status E).trans (D.2.1.trans (BS.trans AR))⟩
  rw [E]
  apply Core.Reach.trans RA
  intro u hu
  subst u
  apply Core.Reach.trans RB
  intro u hu
  change u=b at hu
  subst u
  exact RC

theorem reference_row_dispatch_reach (s : State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) (pc : s.pc=0x158158)
    (hr : s.status=.Running) (C : ReferenceRowConstants s width height y m)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true) (code : ReferenceDispatchCode s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=referenceRowDispatch s) s ∧
    (referenceRowDispatch s).status=s.status := by
  let a := execWords standardRowConstantsWords s
  have A := reference_row_constants s width height y m pc C
  have R := reference_constants_reach s width height y m pc hr C code
  by_cases h : a.pc=0x158188#64
  · have AA : a.spAligned=true := by unfold State.spAligned; rw [A.2.2.2.2.1]; exact C.aligned
    have H0 : a.mem.canRead (a.sp+104#64) 8=true := by rw [A.2.2.1,A.2.2.2.2.1]; exact hr1
    have H1 : a.mem.canRead (a.sp+88#64) 8=true := by rw [A.2.2.1,A.2.2.2.2.1]; exact hr2
    have S := reference_alias_reach a h (R.2.trans hr) AA H0 H1
      (reference_slice_mem s a _ _ A.2.2.1 code.aliasFirst) (reference_slice_mem s a _ _ A.2.2.1 code.aliasSecond)
    have E : referenceRowDispatch s=referenceAliasDispatch a := by unfold referenceRowDispatch; rw [ite_eq_left h]
    refine ⟨?_,(congrArg State.status E).trans (S.2.trans R.2)⟩
    apply Core.Reach.trans R.1
    intro u hu
    change u=a at hu
    subst u
    rw [E]
    exact S.1
  · have E : referenceRowDispatch s=a := by unfold referenceRowDispatch; rw [ite_eq_right h]
    rw [E]
    exact R

#print axioms reference_row_dispatch_reach
end StereoApprox.Canonical
