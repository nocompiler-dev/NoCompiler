import CanonicalFastControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def FastKernelSeparated (width : Nat) (s : State) : Prop :=
  ∀ j : Fin 62, ∀ i<4, 12*width≤
    (0x10590#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat

theorem kernel_code_vector (s : State) (h : FastKernelCode s) : FastVectorCode s := by
  intro j
  let k : Fin 62 := ⟨15+j.val,by have := j.isLt; omega⟩
  have E : 0x10590#64+BitVec.ofNat 64 (4*k.val)=0x105cc#64+BitVec.ofNat 64 (4*j.val) := by
    change 0x10590#64+BitVec.ofNat 64 (4*(15+j.val))=_
    rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  have W : row64Words[k.val]'(by simp [row64Words]) =
      vector64Iteration[j.val]'(by simp [vector64Iteration,vector64Block,vector64Body,vector64Control]) := by
    have H := congrArg (fun ws : List (BitVec 32) => ws[j.val]?) vector64Iteration_measured
    simp only [List.getElem?_take, List.getElem?_drop, show j.val<23 from j.isLt, ite_true] at H
    have A : 15+j.val<row64Words.length := by simp [row64Words]; have := j.isLt; omega
    have B : j.val<vector64Iteration.length := by simp [vector64Iteration,vector64Block,vector64Body,vector64Control]
    rw [List.getElem?_eq_getElem A,List.getElem?_eq_getElem B] at H
    exact Option.some.inj H
  exact ⟨E ▸ ((h k).1.trans W),E ▸ (h k).2⟩

theorem kernel_code_scalar (s : State) (h : FastKernelCode s) : FastScalarCode s := by
  intro j
  let k : Fin 62 := ⟨47+j.val,by have := j.isLt; omega⟩
  have E : 0x10590#64+BitVec.ofNat 64 (4*k.val)=0x1064c#64+BitVec.ofNat 64 (4*j.val) := by
    change 0x10590#64+BitVec.ofNat 64 (4*(47+j.val))=_
    rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  have W : row64Words[k.val]'(by simp [row64Words]) =
      scalar64Iteration[j.val]'(by simp [scalar64Iteration,scalar64Block,scalar64Body,scalar64Store,scalar64Control]) := by
    have H := congrArg (fun ws : List (BitVec 32) => ws[j.val]?) scalar64Iteration_measured
    simp only [List.getElem?_take, List.getElem?_drop, show j.val<14 from j.isLt, ite_true] at H
    have A : 47+j.val<row64Words.length := by simp [row64Words]; have := j.isLt; omega
    have B : j.val<scalar64Iteration.length := by simp [scalar64Iteration,scalar64Block,scalar64Body,scalar64Store,scalar64Control]
    rw [List.getElem?_eq_getElem A,List.getElem?_eq_getElem B] at H
    exact Option.some.inj H
  exact ⟨E ▸ ((h k).1.trans W),E ▸ (h k).2⟩

private theorem outside_subblock (p base : BitVec 64) (size off len : Nat)
    (bound : off+len≤size) (hs : size≤(p-base).toNat) :
    len≤(p-(base+BitVec.ofNat 64 off)).toNat := by
  have B := (p-base).isLt
  have E : p-(base+BitVec.ofNat 64 off)=(p-base)-BitVec.ofNat 64 off := by bv_omega
  rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off<2^64 by omega)]
  omega

theorem kernel_code_frame (s t : State) (width : Nat)
    (code : FastKernelCode s) (sep : FastKernelSeparated width s)
    (frame : ∀ p, 12*width≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p)
    (mono : Typed.MemMono s.mem t.mem) : FastKernelCode t := by
  intro j
  let p := 0x10590#64+BitVec.ofNat 64 (4*j.val)
  have B : t.mem.read32 p=s.mem.read32 p :=
    read32_preserved t.mem s.mem p (fun i hi => frame (p+BitVec.ofNat 64 i) (sep j i hi))
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) mono.1 p 4
  exact ⟨B.trans (code j).1,X.trans (code j).2⟩

/-- The complete vector phase preserves the loaded full kernel symbol
under separation of its output row from all 62 instruction words. -/
theorem fast_kernel_vector_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastKernelEntry width height y src m s)
    (hr : s.status=.Running) (code : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    let g := width.val/4
    let a := rowEntry64 g s
    let b := runN vectorLeft g a
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=b) a ∧
    FastKernelCode b ∧ b.status=.Running := by
  let g := width.val/4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  have AM : a.mem=s.mem := row_entry64_mem g s
  have AC : FastKernelCode a := by intro j; rw [AM]; exact code j
  have AR : a.status=.Running := (row_entry64_status g s).trans hr
  by_cases hg : g=0
  · simp only [show width.val/4=0 from hg,runN]
    change Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=rowEntry64 0 s) (rowEntry64 0 s) ∧ _
    exact ⟨.done rfl,by simpa only [a,hg] using AC,by simpa only [a,hg] using AR⟩
  · have H := fast_vector_entry width height y src m s h (by omega)
    have B : vBase a=s.regs.read 2 := (row_entry64_vector_regs g s hg).1
    have S : FastVectorCodeSeparated g a := by
      intro k hk j i hi
      let q : Fin 62 := ⟨15+j.val,by have := j.isLt; omega⟩
      have P : 0x10590#64+BitVec.ofNat 64 (4*q.val)=0x105cc#64+BitVec.ofNat 64 (4*j.val) := by
        change 0x10590#64+BitVec.ofNat 64 (4*(15+j.val))=_
        rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      rw [B,← P]
      exact outside_subblock _ _ (12*width.val) (48*k) 48 (by omega) (sep q i hi)
    have R := fast_vector_suffix_reach width height y src m 0 g a (by omega) H AR (kernel_code_vector a AC) S
    have E := fast_vector_exit_abi width height y src m s h (by omega)
    have V := fast_vector_suffix_exit width height y src m 0 g a (by omega) H
    have A := fast_vector_suffix_admitted width height y src m 0 g a (by omega) H
    have F := exact_phase vectorLeft vBase 12 g _ a (by have := width.isLt; omega)
      (fast_vector_trace width height y src m 0 g a A)
    have Frame : ∀ p, 12*width.val≤(p-s.regs.read 2).toNat → b.mem.read8 p=s.mem.read8 p := by
      intro p hp
      exact (F.other p (by rw [B]; omega)).trans (congrArg (fun mm : Memory => mm.read8 p) AM)
    exact ⟨R,kernel_code_frame s b width.val code sep Frame E.2.2.2.2.2.2.2.2,V.2.2.2.1.trans AR⟩

private theorem width_tail_eq : ∀ w : Fin 2593,
    (BitVec.ofNat 64 (4*(w.val/4))=BitVec.ofNat 64 w.val) ↔ w.val%4=0 := by native_decide

private theorem vector_exit_contract (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val) :
    let g := width.val/4
    let b := runN vectorLeft g (rowEntry64 g s)
    b.pc=(if g=0 then 0x10630 else 0x10628) ∧
    b.regs.read 2=s.regs.read 2 ∧ b.regs.read 8=BitVec.ofNat 64 width.val ∧
    b.regs.read 9=BitVec.ofNat 64 (4*g) := by
  by_cases hg : width.val/4=0
  · have D := row64_width_dispatch width hw
    have P := row_entry64_pc 0 s h.pc (by rw [h.count]; exact D.1)
      (by rw [h.count,D.2,hg])
    have R := row_entry64_short_regs s
    have N : (BitVec.ofNat 32 width.val).zeroExtend 64=BitVec.ofNat 64 width.val := by
      apply BitVec.eq_of_toNat_eq
      have := width.isLt
      simp [Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
    simp only [hg,runN,ite_true,Nat.mul_zero]
    exact ⟨P,row_entry64_original_ptrs 0 s 2 (by decide),by rw [R.1,h.count,N],R.2.1⟩
  · have E := fast_vector_exit_abi width height y src m s h (by omega)
    exact ⟨E.1.trans (ite_eq_right hg).symm,E.2.2.2.1,E.2.2.2.2.1,E.2.2.2.2.2.1⟩

theorem fast_kernel_transition_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running) (code : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    let g := width.val/4
    let n := width.val%4
    let b := runN vectorLeft g (rowEntry64 g s)
    let c := rowTransition64 g n b
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=c) b ∧
    FastKernelCode c ∧ c.status=.Running ∧ (0<n → sBase c=s.regs.read 2+BitVec.ofNat 64 (48*g)) := by
  let g := width.val/4
  let n := width.val%4
  let b := runN vectorLeft g (rowEntry64 g s)
  let c := rowTransition64 g n b
  have E := vector_exit_contract width height y src m s h hw
  have V := fast_kernel_vector_reach width height y src m s h hr code sep
  have D : (b.regs.read 9=b.regs.read 8) ↔ n=0 := by
    rw [E.2.2.2,E.2.2.1]
    exact width_tail_eq width
  have R := fast_transition_reach g n b E.1 V.2.2 V.2.1 D
  have M := transition64_mem g n b
  have C : FastKernelCode c := by intro j; rw [M]; exact V.2.1 j
  have T : c.status=.Running := (row_transition64_status g n b).trans V.2.2
  refine ⟨R,C,T,?_⟩
  intro hn
  have P := row_transition64_tail g n b (by omega) E.1 (fun he => by have := D.mp he; omega)
  have O : c.regs.read 11=s.regs.read 2+BitVec.ofNat 64 (48*g)+8#64 := by
    rw [P.2.2.1,E.2.1,E.2.2.2,(row64_tail_offsets width).1]
    rfl
  unfold sBase
  rw [O]
  bv_omega

theorem fast_kernel_scalar_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running) (code : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    let g := width.val/4
    let n := width.val%4
    let c := rowTransition64 g n (runN vectorLeft g (rowEntry64 g s))
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=fastKernelRow width.val s) c := by
  let g := width.val/4
  let n := width.val%4
  let c := rowTransition64 g n (runN vectorLeft g (rowEntry64 g s))
  by_cases hn : n=0
  · exact .done (by unfold fastKernelRow; change c=runN scalarLeft n c; rw [hn]; rfl)
  · have T := fast_kernel_transition_reach width height y src m s h hw hr code sep
    have H : FastScalarSuffix width height y src m (4*g) n c := by
      by_cases hg : g=0
      · exact fast_scalar_short_row width height y src m s h hg (by omega)
      · exact fast_scalar_after_vector width height y src m s h (by omega) (by omega)
    have S : FastScalarCodeSeparated n c := by
      intro k hk j i hi
      let q : Fin 62 := ⟨47+j.val,by have := j.isLt; omega⟩
      have P : 0x10590#64+BitVec.ofNat 64 (4*q.val)=0x1064c#64+BitVec.ofNat 64 (4*j.val) := by
        change 0x10590#64+BitVec.ofNat 64 (4*(47+j.val))=_
        rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
      have B : sBase c=s.regs.read 2+BitVec.ofNat 64 (48*g) := T.2.2.2 (by omega)
      have O : sBase c+BitVec.ofNat 64 (12*k)=s.regs.read 2+BitVec.ofNat 64 (48*g+12*k) := by rw [B,add_offsets]
      rw [O,← P]
      exact outside_subblock _ _ (12*width.val) (48*g+12*k) 12 (by omega) (sep q i hi)
    exact fast_scalar_suffix_reach width height y src m (4*g) n c (by omega) H T.2.2.1
      (kernel_code_scalar c T.2.1) S

/-- Every instruction of the actual measured positive-width FP64 row symbol
is fetched, from the ABI entry through RET, under a single data/code contract. -/
theorem fast_kernel_hardware_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running) (code : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=fastKernelReturn width.val s) s := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  let d := fastKernelRow width.val s
  have D := row64_width_dispatch width hw
  have A := fast_entry_reach g s h.pc hr code (by rw [h.count]; exact D.1)
    (by rw [h.count]; exact D.2)
  have V := fast_kernel_vector_reach width height y src m s h hr code sep
  have T := fast_kernel_transition_reach width height y src m s h hw hr code sep
  have S := fast_kernel_scalar_reach width height y src m s h hw hr code sep
  have C := code ⟨61,by decide⟩
  have F := fast_kernel_fetched_ret width height y src m s h hw hr C.1 C.2
    (fun j hj => sep ⟨61,by decide⟩ j hj)
  have R : Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=fastKernelReturn width.val s) d := by
    have H := fetched_word d 0xd65f03c0 (.ret (.gpr 30))
    -- deterministic fetched step established by the same loaded word contract
    have E := fast_kernel_row_exact width height y src m s h hw
    have P : d.pc=0x10684 := E.2.2
    have Status : d.status=.Running := (fast_kernel_row_status width height y src m s h).trans hr
    have Mono := fast_kernel_return_mono width height y src m s h hw
    have MM : (fastKernelReturn width.val s).mem=d.mem := rfl
    have M : Typed.MemMono s.mem d.mem := by rw [← MM]; exact Mono
    have K := kernel_code_frame s d width.val code sep E.2.1 M
    have W := K ⟨61,by decide⟩
    have RW : d.mem.read32 d.pc=0xd65f03c0 := by rw [P]; exact W.1
    have X : d.mem.canExec d.pc 4=true := by rw [P]; exact W.2
    have Step := H (by decide) Status (by rw [P]; decide) X RW
    refine .step trivial ⟨_,F⟩ ?_
    intro u hu
    exact .done (Step.2 u hu)
  apply Core.Reach.trans A
  intro u hu
  change u=a at hu
  subst u
  apply Core.Reach.trans V.1
  intro u hu
  change u=b at hu
  subst u
  apply Core.Reach.trans T.1
  intro u hu
  change u=c at hu
  subst u
  apply Core.Reach.trans S
  intro u hu
  change u=d at hu
  subst u
  exact R

/-- Hardware execution to the ABI return address with exact pre-fallback XYZ
bits and the output-byte frame. -/
theorem fast_kernel_hardware_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running) (code : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t =>
        (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
          fastPreWord width height y m src 0 j) ∧
        (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
        t.pc=s.regs.read 30 ∧
        (∀ r : BitVec 5, 19≤r.toNat → t.regs.read r=s.regs.read r)) s := by
  apply Core.Reach.mono _ (fast_kernel_hardware_reach width height y src m s h hw hr code sep)
  intro t ht
  rw [ht]
  exact fast_kernel_return_exact width height y src m s h hw

#print axioms fast_kernel_hardware_exact
#print axioms fast_kernel_hardware_reach
end StereoApprox.Canonical
