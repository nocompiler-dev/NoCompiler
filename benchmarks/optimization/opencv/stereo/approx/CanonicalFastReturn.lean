import CanonicalFastEntry
import RowABI
import CanonicalFetched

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

/-- The counted vector phase preserves the two live fallback SIMD constants. -/
theorem fast_vector_fallback_live (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+4*n≤width.val) (h : FastVectorSuffix width height y src m start n s)
    (r : BitVec 5) (hr : r=13 ∨ r=14) :
    (runN vectorLeft n s).readVReg128 r=s.readVReg128 r := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    have H := fast_vector_suffix_head width height y src m start n s h
    have F := vector64_iteration_fallback_live s r hr H.hw H.hx H.ho
    cases n with
    | zero => exact F
    | succ n =>
      have N := fast_vector_suffix_next width height y src m start (n+1) s (by omega) (by omega) h
      exact (ih (start+4) (vectorLeft s) (by omega) N).trans F

theorem fast_scalar_fallback_live (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n≤width.val) (h : FastScalarSuffix width height y src m start n s)
    (r : BitVec 5) (hr : r=13 ∨ r=14) :
    (runN scalarLeft n s).readVReg128 r=s.readVReg128 r := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    have H := fast_scalar_suffix_head width height y src m start n s h
    have F := scalar64_iteration_fallback_live s r hr H.hw H.hx H.ho0 H.ho1
    cases n with
    | zero => exact F
    | succ n =>
      have N := fast_scalar_suffix_next width height y src m start (n+1) s (by omega) (by omega) h
      exact (ih (start+1) (scalarLeft s) (by omega) N).trans F

/-- Whole-kernel memory permission monotonicity, including the empty scalar
or vector phases and the decoded RET. -/
theorem fast_kernel_return_mono (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (fastKernelReturn width.val s).mem := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  have A : NoCompiler.ISA.AArch64.Typed.MemMono s.mem a.mem := by
    rw [row_entry64_mem]; exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
  have B : NoCompiler.ISA.AArch64.Typed.MemMono a.mem b.mem := by
    by_cases hg : g=0
    · simp only [b,hg,runN]; exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
    · have V := fast_vector_entry width height y src m s h (by omega : 0<width.val/4)
      exact (fast_vector_suffix_exit width height y src m 0 g a (by omega) V).2.2.1
  have C : NoCompiler.ISA.AArch64.Typed.MemMono b.mem c.mem := by
    rw [transition64_mem]; exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
  have D : NoCompiler.ISA.AArch64.Typed.MemMono c.mem (runN scalarLeft n c).mem := by
    by_cases hn : n=0
    · simp only [hn,runN]; exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
    · have S : FastScalarSuffix width height y src m (4*g) n c := by
        by_cases hg : g=0
        · exact fast_scalar_short_row width height y src m s h hg (by omega)
        · exact fast_scalar_after_vector width height y src m s h (by omega) (by omega)
      exact (fast_scalar_suffix_exit width height y src m (4*g) n c (by omega) S).2.1
  have E (q : Arm64.State) : (execWords (row64Words.drop 61) q).mem=q.mem := by
    rw [show row64Words.drop 61=[0xd65f03c0] by decide]
    have J : execWords [0xd65f03c0] q=q.setPC (q.regs.read 30) := rfl
    rw [J]; rfl
  unfold fastKernelReturn
  rw [E]
  exact A.trans (B.trans (C.trans D))

theorem fast_kernel_row_status (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) :
    (fastKernelRow width.val s).status=s.status := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  have A := row_entry64_status g s
  have B : b.status=a.status := by
    by_cases hg : g=0
    · simp only [b,hg,runN]
    · have V := fast_vector_entry width height y src m s h (by omega : 0<width.val/4)
      exact (fast_vector_suffix_exit width height y src m 0 g a (by omega) V).2.2.2.1
  have C := row_transition64_status g n b
  have D : (runN scalarLeft n c).status=c.status := by
    by_cases hn : n=0
    · simp only [hn,runN]
    · have S : FastScalarSuffix width height y src m (4*g) n c := by
        by_cases hg : g=0
        · exact fast_scalar_short_row width height y src m s h hg (by omega)
        · exact fast_scalar_after_vector width height y src m s h (by omega) (by omega)
      exact (fast_scalar_suffix_exit width height y src m (4*g) n c (by omega) S).2.2.1
  exact D.trans (C.trans (B.trans A))

/-- Fetch the measured RET from the kernel's decoded row exit. Only the
output row is writable by the kernel, and the RET bytes must be outside it. -/
theorem fast_kernel_fetched_ret (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running)
    (hc : s.mem.read32 0x10684=0xd65f03c0)
    (hx : s.mem.canExec 0x10684 4=true)
    (hs : ∀ j<4, 12*width.val≤
      (0x10684#64+BitVec.ofNat 64 j-s.regs.read 2).toNat) :
    NoCompiler.ISA.AArch64.HwStep Arm64.noSyscalls
      (fastKernelRow width.val s) (fastKernelReturn width.val s) := by
  let a := fastKernelRow width.val s
  have H := fast_kernel_row_exact width height y src m s h hw
  have P : a.pc=0x10684 := H.2.2
  have R : a.status=.Running := (fast_kernel_row_status width height y src m s h).trans hr
  have M := fast_kernel_return_mono width height y src m s h hw
  have E : fastKernelReturn width.val s=a.setPC (a.regs.read 30) := by
    unfold fastKernelReturn
    rw [show row64Words.drop 61=[0xd65f03c0] by decide]
    rfl
  rw [E] at M
  change NoCompiler.ISA.AArch64.Typed.MemMono s.mem a.mem at M
  have X : a.mem.canExec a.pc 4=true := by
    rw [P, NoCompiler.ISA.AArch64.Adequacy.canExec_congr M.1]
    exact hx
  have C : a.mem.read32 a.pc=0xd65f03c0 := by
    rw [P, ← hc]
    exact read32_preserved _ _ _ (fun j hj => H.2.1 _ (hs j hj))
  have F := fetched_word a 0xd65f03c0 (.ret (.gpr 30)) (by native_decide) R
    (by rw [P]; decide) X C
  unfold fastKernelReturn
  rw [show row64Words.drop 61=[0xd65f03c0] by decide]
  exact F.1

private theorem runN_sp (step : Arm64.State → Arm64.State)
    (h : ∀ s, (step s).sp=s.sp) (n : Nat) (s : Arm64.State) :
    (runN step n s).sp=s.sp := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (step s)).trans (h s)

/-- The actual FP64 row symbol, including RET, leaves the caller SP intact. -/
theorem fast_kernel_return_sp (width : Nat) (s : Arm64.State) :
    (fastKernelReturn width s).sp=s.sp := by
  let g := width/4
  let n := width%4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  have A := row_entry64_sp g s
  have B := runN_sp vectorLeft vector64_iteration_sp g a
  have C := row_transition64_sp g n b
  have D := runN_sp scalarLeft scalar64_iteration_sp n c
  have E := row64_slice_sp (row64Words.drop 61) (runN scalarLeft n c)
    (fun _ h => List.mem_of_mem_drop h)
  exact E.trans (D.trans (C.trans (B.trans A)))

/-- The measured FP64 kernel preserves the two live fallback constants all
the way through its actual RET. -/
theorem fast_kernel_return_fallback_live (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastKernelEntry width height y src m s) (hw : 0<width.val)
    (r : BitVec 5) (hr : r=13 ∨ r=14) :
    (fastKernelReturn width.val s).readVReg64 r=s.readVReg64 r := by
  let g := width.val/4
  let n := width.val%4
  let a := rowEntry64 g s
  let b := runN vectorLeft g a
  let c := rowTransition64 g n b
  have A := row_entry64_fallback_live g s r hr
  have B : b.readVReg128 r=a.readVReg128 r := by
    by_cases hg : g=0
    · simp only [b,hg,runN]
    · have V := fast_vector_entry width height y src m s h (by omega : 0<width.val/4)
      exact fast_vector_fallback_live width height y src m 0 g a (by omega) V r hr
  have C := row_transition64_fallback_live g n b r hr
  have D : (runN scalarLeft n c).readVReg128 r=c.readVReg128 r := by
    by_cases hn : n=0
    · simp only [hn,runN]
    · have S : FastScalarSuffix width height y src m (4*g) n c := by
        by_cases hg : g=0
        · exact fast_scalar_short_row width height y src m s h hg (by omega)
        · exact fast_scalar_after_vector width height y src m s h (by omega) (by omega)
      exact fast_scalar_fallback_live width height y src m (4*g) n c (by omega) S r hr
  have E (q : Arm64.State) : (execWords (row64Words.drop 61) q).readVReg128 r=q.readVReg128 r := by
    rw [show row64Words.drop 61=[0xd65f03c0] by decide]
    have J : execWords [0xd65f03c0] q=q.setPC (q.regs.read 30) := rfl
    rw [J]; rfl
  unfold fastKernelReturn State.readVReg64
  rw [E]
  exact congrArg (fun v : BitVec 128 => v.truncate 64) (D.trans (C.trans (B.trans A)))

end StereoApprox.Canonical
