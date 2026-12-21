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

end StereoApprox.Canonical
