import CanonicalFastEntry

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The complete decoded kernel preserves its caller's callee-saved GPRs
and return address through both counted phases. -/
theorem fast_kernel_callee_regs (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (r : BitVec 5) (hr : 19≤r.toNat) :
    (fastKernelRow width.val s).regs.read r=s.regs.read r := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  have h8 : r≠8 := by intro e; subst r; contradiction
  have h10 : r≠10 := by intro e; subst r; contradiction
  have h11 : r≠11 := by intro e; subst r; contradiction
  have h12 : r≠12 := by intro e; subst r; contradiction
  have h13 : r≠13 := by intro e; subst r; contradiction
  have A : a.regs.read r=s.regs.read r := row_entry64_callee_regs g s r hr
  have B : b.regs.read r=a.regs.read r := by
    by_cases hg : g=0
    · simp only [b,hg,runN]
    · have H := fast_vector_entry width height y src m s h (by omega : 0<width.val/4)
      have V := fast_vector_suffix_exit width height y src m 0 g a (by omega : 0+4*g≤width.val) H
      exact V.1 r h10 h11 h12 h13
  have C : c.regs.read r=b.regs.read r := transition64_callee_regs g n b r hr
  have D : (runN scalarLeft n c).regs.read r=c.regs.read r := by
    by_cases hn : n=0
    · simp only [hn,runN]
    · have S : FastScalarSuffix width height y src m (4*g) n c := by
        by_cases hg : g=0
        · exact fast_scalar_short_row width height y src m s h hg (by omega)
        · exact fast_scalar_after_vector width height y src m s h (by omega) (by omega)
      have T := fast_scalar_suffix_exit width height y src m (4*g) n c (by omega : 4*g+n≤width.val) S
      exact T.1 r h8 h10 h11 h12
  exact D.trans (C.trans (B.trans A))

/-- Execute the actual RET word in the measured symbol. -/
def fastKernelReturn (width : Nat) (s : Arm64.State) : Arm64.State :=
  execWords (row64Words.drop 61) (fastKernelRow width s)

theorem fast_kernel_return_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val) :
    let t := fastKernelReturn width.val s
    (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastPreWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=s.regs.read 30 ∧
    (∀ r : BitVec 5, 19≤r.toNat → t.regs.read r=s.regs.read r) := by
  let a := fastKernelRow width.val s
  have H := fast_kernel_row_exact width height y src m s h hw
  have E : execWords (row64Words.drop 61) a=a.setPC (a.regs.read 30) := by
    rw [show row64Words.drop 61=[0xd65f03c0] by decide]
    rfl
  dsimp only [fastKernelReturn]
  change (∀ j<3*width.val, (execWords (row64Words.drop 61) a).mem.read32 _=_) ∧ _
  rw [E]
  simp only [State.setPC]
  exact ⟨H.1,H.2.1,fast_kernel_callee_regs width height y src m s h hw 30 (by decide),
    fun r hr => fast_kernel_callee_regs width height y src m s h hw r hr⟩

end StereoApprox.Canonical
