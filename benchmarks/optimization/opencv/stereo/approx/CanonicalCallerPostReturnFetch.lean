import CanonicalCallerFallbackSetup
import CanonicalCallerFallbackFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure FallbackSetupCode (s : State) : Prop where
  ret : FallbackSliceCode s 0x1028d40 callerReturnWords
  guard : FallbackSliceCode s 0x1028eb4 (callerFallbackSetupWords.take 2)
  fp : FallbackSliceCode s 0x1028ebc ((callerFallbackSetupWords.drop 2).take 3)
  ptr : FallbackSliceCode s 0x1028ec8 (callerFallbackSetupWords.drop 5)

private theorem fallback_guard_fetch (a : State) (apc : a.pc=0x1028eb4)
    (hr : a.status=.Running) (code : FallbackSliceCode a 0x1028eb4 (callerFallbackSetupWords.take 2)) :
    FetchTrace (callerFallbackSetupWords.take 2) a := by
  apply fallback_slice_fetch a 0x1028eb4 (callerFallbackSetupWords.take 2) hr code (by decide) (by decide)
  intro j
  have J : j.val=0 ∨ j.val=1 := by
    have H : j.val<2 := by simpa [callerFallbackSetupWords] using j.isLt
    omega
  rcases J with J|J
  all_goals rw [J]; refine ⟨rfl,rfl,?_⟩
  · exact apc.trans (by decide)
  · exact congrArg (fun p : BitVec 64 => p+4#64) apc

theorem fallback_setup_reach (s : State) (pc : s.pc=0x1028d40)
    (hr : s.status=.Running) (code : FallbackSetupCode s)
    (hw : (s.mem.read32 (s.regs.read 22+12#64)).slt 1#32=false)
    (M : CallerFallbackSetupMemory s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=callerFallbackEntry s) s ∧
    (callerFallbackEntry s).status=s.status := by
  let a := execWords callerReturnWords s
  let b := execWords (callerFallbackSetupWords.take 2) a
  let c := execWords ((callerFallbackSetupWords.drop 2).take 3) b
  have A := caller_return_width s pc M.widthRead
  obtain ⟨apc,aw,am,asp,ar,av⟩ := A
  have AS : a.status=s.status := (caller_return_prefix_frame s M.widthRead ⟨1,by decide⟩).2.1
  have B := caller_fallback_positive a apc (by rw [aw]; simpa using hw)
  obtain ⟨bpc,br,bm,bsp,bv⟩ := B
  have BS : b.status=a.status := fallback_guard_status a (by rw [aw]; simpa using hw)
  have ba : b.spAligned=true := by unfold State.spAligned; rw [bsp,asp]; exact M.aligned
  have bmin : b.mem.canRead (b.regs.read 29+(-56#64)) 8=true := by rw [bm,am,br,ar 29 (by decide)]; exact M.minRead
  have byread : b.mem.canRead (b.sp+128#64) 16=true := by rw [bm,am,bsp,asp]; exact M.yRead
  have C := caller_fallback_fp_setup b ba bmin byread
  obtain ⟨cmn,cy,cm,cr,csp,cpc,cv⟩ := C
  have CS : c.status=b.status := (fallback_fp_prefix_frame b ba bmin byread ⟨3,by decide⟩).2.1
  have ca : c.spAligned=true := by unfold State.spAligned; rw [csp,bsp,asp]; exact M.aligned
  have c0 : c.mem.canRead (c.sp+88#64) 8=true := by rw [cm,bm,am,csp,bsp,asp]; exact M.outRead
  have c1 : c.mem.canRead (c.sp+112#64) 8=true := by rw [cm,bm,am,csp,bsp,asp]; exact M.sourceStepRead
  have c2 : c.mem.canRead (c.sp+120#64) 8=true := by rw [cm,bm,am,csp,bsp,asp]; exact M.sourceBaseRead
  have CP : c.pc=0x1028ec8 := by rw [cpc,bpc]; decide
  have RA : FetchTrace callerReturnWords s := by
    apply fallback_slice_fetch s 0x1028d40 callerReturnWords hr code.ret (by decide) (by decide)
    intro j
    have F := caller_return_prefix_frame s M.widthRead ⟨j.val,by simpa [callerReturnWords] using j.isLt⟩
    exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩
  have RB := fallback_guard_fetch a apc (AS.trans hr) (slice_code_mem s a _ _ am code.guard)
  have RC : FetchTrace ((callerFallbackSetupWords.drop 2).take 3) b := by
    apply fallback_slice_fetch b 0x1028ebc _ (BS.trans (AS.trans hr))
      (slice_code_mem s b _ _ (bm.trans am) code.fp) (by decide) (by decide)
    intro j
    have F := fallback_fp_prefix_frame b ba bmin byread
      ⟨j.val,by have H := j.isLt; change j.val<3 at H; omega⟩
    exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) bpc)⟩
  have RD : FetchTrace (callerFallbackSetupWords.drop 5) c := by
    apply fallback_slice_fetch c 0x1028ec8 _ (CS.trans (BS.trans (AS.trans hr)))
      (slice_code_mem s c _ _ (cm.trans (bm.trans am)) code.ptr) (by decide) (by decide)
    intro j
    have F := fallback_pointer_prefix_frame c ca c0 c1 c2
      ⟨j.val,by simpa [callerFallbackSetupWords] using j.isLt⟩
    exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) CP)⟩
  have E : callerFallbackEntry s=execWords (callerFallbackSetupWords.drop 5) c := by
    unfold callerFallbackEntry c b a
    rw [← exec_append,← exec_append,← exec_append]
    rfl
  have DS : (execWords (callerFallbackSetupWords.drop 5) c).status=c.status := by
    have F := fallback_pointer_prefix_frame c ca c0 c1 c2 ⟨6,by decide⟩
    exact F.2.1
  refine ⟨?_,(congrArg State.status E).trans (DS.trans (CS.trans (BS.trans AS)))⟩
  apply Core.Reach.trans (fetched_trace callerReturnWords s RA)
  intro t ht
  change t=a at ht
  subst t
  apply Core.Reach.trans (fetched_trace (callerFallbackSetupWords.take 2) a RB)
  intro t ht
  change t=b at ht
  subst t
  apply Core.Reach.trans (fetched_trace ((callerFallbackSetupWords.drop 2).take 3) b RC)
  intro t ht
  change t=c at ht
  subst t
  rw [E]
  exact fetched_trace (callerFallbackSetupWords.drop 5) c RD

end StereoApprox.Canonical
