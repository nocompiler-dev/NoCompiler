import CanonicalCallerPostReturnFetch
import CanonicalCallerKernelFetch
import CanonicalCallerSuffix

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The output row excludes the measured code used after returning from the
projection symbol. Addresses are relative to the actual linked caller ELF. -/
def CallerSliceSeparated (width : Nat) (s : State) (base : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∀ j : Fin ws.length, ∀ i<4, 12*width≤
    (base+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat

structure CallerPostCodeSeparated (width : Nat) (s : State) : Prop where
  ret : CallerSliceSeparated width s 0x1028d40 callerReturnWords
  guard : CallerSliceSeparated width s 0x1028eb4 (callerFallbackSetupWords.take 2)
  fp : CallerSliceSeparated width s 0x1028ebc ((callerFallbackSetupWords.drop 2).take 3)
  ptr : CallerSliceSeparated width s 0x1028ec8 (callerFallbackSetupWords.drop 5)
  loop : ∀ j : Fin 31, ∀ i<4, 12*width≤
    (0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat

private theorem caller_slice_transport (width : Nat) (s t : State) (base : BitVec 64)
    (ws : List (BitVec 32)) (code : FallbackSliceCode s base ws)
    (sep : CallerSliceSeparated width s base ws)
    (F : ∀ p, 12*width≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p)
    (M : Typed.MemMono s.mem t.mem) : FallbackSliceCode t base ws := by
  intro j
  let p := base+BitVec.ofNat 64 (4*j.val)
  have R := read32_preserved t.mem s.mem p (fun i hi => F (p+BitVec.ofNat 64 i) (sep j i hi))
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) M.1 p 4
  exact ⟨R.trans (code j).1,X.trans (code j).2⟩

private theorem post_setup_code_transport (width : Nat) (s t : State)
    (code : FallbackSetupCode s) (sep : CallerPostCodeSeparated width s)
    (F : ∀ p, 12*width≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p)
    (M : Typed.MemMono s.mem t.mem) : FallbackSetupCode t :=
  ⟨caller_slice_transport width s t _ _ code.ret sep.ret F M,
    caller_slice_transport width s t _ _ code.guard sep.guard F M,
    caller_slice_transport width s t _ _ code.fp sep.fp F M,
    caller_slice_transport width s t _ _ code.ptr sep.ptr F M⟩

private theorem post_loop_code_transport (width : Nat) (s t : State)
    (code : FallbackLoopCode s) (sep : CallerPostCodeSeparated width s)
    (F : ∀ p, 12*width≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p)
    (M : Typed.MemMono s.mem t.mem) : FallbackLoopCode t := by
  refine ⟨caller_slice_transport width s t _ _ code.body ?_ F M,
    caller_slice_transport width s t _ _ code.advance ?_ F M,
    caller_slice_transport width s t _ _ code.range ?_ F M,
    caller_slice_transport width s t _ _ code.minimum ?_ F M,
    caller_slice_transport width s t _ _ code.jump ?_ F M⟩
  · intro j i hi
    have J : j.val<19 := by simpa [callerFallbackWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨0+j.val,by omega⟩
    have E : 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(0+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change 12*width≤(0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat
    rw [E]
    exact sep.loop k i hi
  · intro j i hi
    have J : j.val<4 := by simpa [fallbackAdvanceWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨19+j.val,by omega⟩
    have E : 0x1028f30#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(19+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change 12*width≤(0x1028f30#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat
    rw [E]
    exact sep.loop k i hi
  · intro j i hi
    have J : j.val<4 := by simpa [fallbackRangeWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨23+j.val,by omega⟩
    have E : 0x1028f40#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(23+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change 12*width≤(0x1028f40#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat
    rw [E]
    exact sep.loop k i hi
  · intro j i hi
    have J : j.val<3 := by simpa [fallbackMinWords,callerFallbackControlWords,callerFallbackWords] using j.isLt
    let k : Fin 31 := ⟨27+j.val,by omega⟩
    have E : 0x1028f50#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(27+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change 12*width≤(0x1028f50#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat
    rw [E]
    exact sep.loop k i hi
  · intro j i hi
    have J : j.val<1 := by simp
    let k : Fin 31 := ⟨30+j.val,by omega⟩
    have E : 0x1028f5c#64+BitVec.ofNat 64 (4*j.val)=0x1028ee4#64+BitVec.ofNat 64 (4*k.val) := by
      change _=0x1028ee4#64+BitVec.ofNat 64 (4*(30+j.val))
      rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    change 12*width≤(0x1028f5c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 2).toNat
    rw [E]
    exact sep.loop k i hi

private theorem caller_fallback_code_mem (s t : State) (hm : t.mem=s.mem)
    (code : FallbackLoopCode s) : FallbackLoopCode t :=
  ⟨slice_code_mem s t _ _ hm code.body,slice_code_mem s t _ _ hm code.advance,
    slice_code_mem s t _ _ hm code.range,slice_code_mem s t _ _ hm code.minimum,
    slice_code_mem s t _ _ hm code.jump⟩

private theorem caller_loop_separation (width : Nat) (s t : State)
    (base : fallbackOutBase t=s.regs.read 2) (sep : CallerPostCodeSeparated width s) :
    FallbackLoopCodeSeparated t width := by
  intro k hk j i hi
  rw [base]
  let p := 0x1028ee4#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i
  have H := sep.loop j i hi
  change 12≤(p-(s.regs.read 2+BitVec.ofNat 64 (12*k))).toNat
  have E : p-(s.regs.read 2+BitVec.ofNat 64 (12*k))=(p-s.regs.read 2)-BitVec.ofNat 64 (12*k) := by bv_omega
  rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have B := (p-s.regs.read 2).isLt
  change 12*width≤(p-s.regs.read 2).toNat at H
  rw [Nat.mod_eq_of_lt (show 12*k<2^64 by omega)]
  omega

/-- Complete fetched specialized row from the measured pre-BLR caller state
through the actual kernel, post-return setup and counted fallback. -/
theorem fast_caller_row_hardware_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val)
    (H : FallbackInitialData width height y m src s) (P : FallbackProtected width s)
    (hr : s.status=.Running) (callCode : FastCallCode s)
    (kernelCode : FastKernelCode s) (kernelSep : FastKernelSeparated width.val s)
    (setupCode : FallbackSetupCode s) (loopCode : FallbackLoopCode s)
    (postSep : CallerPostCodeSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN fallbackStep width.val (callerFallbackEntry
        (fastKernelReturn width.val (execWords callerCallWords s)))) s := by
  let a := execWords callerCallWords s
  let r := fastKernelReturn width.val a
  let b := callerFallbackEntry r
  have F := fast_caller_return_frame width height y src m s h hw
  have E := fast_caller_return_exact width height y src m s h hw
  have R := fallback_return_data_frame width height y m src s r H P
    E.2.2 F.1 F.2.1 F.2.2.1 F.2.2.2 E.2.1
  have AC := fast_caller_kernel_entry width height y src m s h
  have A := caller_kernel_call s h.pc h.aligned h.targetRead
  have AR : a.status=.Running := A.2.2.2.2.2.2.2.2.2.trans hr
  have RR : r.status=.Running := (fast_kernel_row_status width height y src m a AC.1).trans AR
  have K := fast_caller_kernel_reach width height y src m s h hw hr callCode kernelCode kernelSep
  have SC := post_setup_code_transport width.val s r setupCode postSep E.2.1 F.2.2.2
  have LC := post_loop_code_transport width.val s r loopCode postSep E.2.1 F.2.2.2
  have Setup := fallback_setup_reach r R.1.pc RR SC R.1.positive R.1.setup
  have I := fallback_suffix_from_return width height y m src r R.1
  have B := caller_fallback_entry_effect r R.1.pc R.1.positive R.1.setup
  have base : fallbackOutBase b=s.regs.read 2 := by
    unfold fallbackOutBase
    rw [B.2.2.1,R.2]
    bv_omega
  have mem : b.mem=r.mem := B.2.2.2.2.2.2.2.1
  have Head : FallbackSuffix width height y m src 0 width.val b := by
    refine ⟨I,?_⟩
    intro j hj k hk
    rw [base,mem,show 12*j+4*k=4*(3*j+k) by omega,E.1 (3*j+k) (by omega)]
    unfold fastPreWord
    rw [show (3*j+k)/3=j by omega,show (3*j+k)%3=k by omega]
  have L := fallback_suffix_reach width height y m src 0 width.val b (by omega) Head
    (Setup.2.trans RR) (caller_fallback_code_mem r b mem LC)
    (caller_loop_separation width.val s b base postSep)
  apply Core.Reach.trans K
  intro t ht
  change t=r at ht
  subst t
  apply Core.Reach.trans Setup.1
  intro t ht
  change t=b at ht
  subst t
  exact L

theorem fast_caller_row_hardware_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val)
    (H : FallbackInitialData width height y m src s) (P : FallbackProtected width s)
    (hr : s.status=.Running) (callCode : FastCallCode s)
    (kernelCode : FastKernelCode s) (kernelSep : FastKernelSeparated width.val s)
    (setupCode : FallbackSetupCode s) (loopCode : FallbackLoopCode s)
    (postSep : CallerPostCodeSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
        fastFinalWord width height y m src 0 j) ∧
        (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
        t.pc=0x1028b64) s := by
  apply Core.Reach.mono _ (fast_caller_row_hardware_reach width height y src m s h hw H P hr
    callCode kernelCode kernelSep setupCode loopCode postSep)
  intro t ht
  rw [ht]
  exact fast_caller_row_from_entry width height y src m s h hw H P

#print axioms fast_caller_row_hardware_exact
end StereoApprox.Canonical
