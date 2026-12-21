import CanonicalFastSetupFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem kernel_code_same_mem (s t : State) (h : t.mem=s.mem)
    (code : FastKernelCode s) : FastKernelCode t := by
  intro j
  rw [h]
  exact code j

private theorem cond_status (s : State) (c : CondCode) (off : BitVec 64) :
    (exec (.bCond c off) s).status=s.status := by
  change (if ConditionHolds c s.pstate then s.setPC (s.pc+off) else s.advancePC).status=_
  split <;> rfl

theorem fast_entry_reach (g : Nat) (s : State) (pc : s.pc=0x10590)
    (hr : s.status=.Running) (code : FastKernelCode s)
    (hn : ((s.regs.read 3).truncate 32).slt 1#32=false)
    (hg : (4#32).ule ((s.regs.read 3).truncate 32)=decide (g≠0)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=rowEntry64 g s) s := by
  let a := execWords (row64Words.take 2) s
  let b := execWords widenPrefix64 a
  let c := execWords [0x7100107f,0x54000062] b
  have A := entry_guard64 s
  have AP : a.pc=0x10598 := by rw [A.1,hn,pc]; rfl
  have AR : a.status=s.status := by
    change (exec (.bCond .LT 240) (execWords [0x7100047f] s)).status=_
    exact (cond_status _ .LT 240).trans (by rfl)
  have AC := kernel_code_same_mem s a A.2 code
  have BP : b.pc=0x105a4 := by change a.pc+4#64+4#64+4#64=_; rw [AP]; rfl
  have BR : b.status=a.status := rfl
  have BC := kernel_code_same_mem a b (prefix64 a).1 AC
  have CR : c.status=b.status := by
    change (exec (.bCond .CS 12) (execWords [0x7100107f] b)).status=_
    exact (cond_status _ .CS 12).trans (by rfl)
  have C := dispatch_four b
  have CC := kernel_code_same_mem b c C.2 BC
  have R : b.regs.read 3=s.regs.read 3 := by change a.regs.read 3=_; exact congrArg (fun r : RegFile => r.read 3) (guard64_regs s)
  have CP : c.pc=if g=0 then 0x105ac else 0x105b4 := by
    rw [C.1,R,hg,BP]
    by_cases h : g=0 <;> simp [h] <;> decide
  have F0 := fetched_trace (row64Words.take 2) s (fast_guard_fetch s pc hr code)
  have F1 := fetched_trace widenPrefix64 a (fast_widen_fetch a AP (AR.trans hr) AC)
  have F2 := fetched_trace [0x7100107f,0x54000062] b (fast_dispatch_fetch b BP (BR.trans (AR.trans hr)) BC)
  apply Core.Reach.trans F0
  intro u hu
  change u=a at hu
  subst u
  apply Core.Reach.trans F1
  intro u hu
  change u=b at hu
  subst u
  apply Core.Reach.trans F2
  intro u hu
  change u=c at hu
  subst u
  have RR := CR.trans (BR.trans (AR.trans hr))
  by_cases h : g=0
  · have P := CP.trans (ite_eq_left h)
    have F := fetched_trace ((row64Words.drop 7).take 2) c (fast_short_fetch c P RR CC)
    simpa only [rowEntry64,h,ite_true] using F
  · have P := CP.trans (ite_eq_right h)
    have F := fetched_trace vectorSetup64 c (fast_vector_setup_fetch c P RR CC)
    simpa only [rowEntry64,h,ite_false] using F

/-- Fetched vector exit and scalar-tail setup, including the branch directly
to RET for a zero remainder. -/
theorem fast_transition_reach (g n : Nat) (s : State)
    (pc : s.pc=if g=0 then 0x10630 else 0x10628)
    (hr : s.status=.Running) (code : FastKernelCode s)
    (hd : (s.regs.read 9=s.regs.read 8) ↔ n=0) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=rowTransition64 g n s) s := by
  have tail (q : State) (hp : q.pc=0x10630) (hstatus : q.status=.Running)
      (hc : FastKernelCode q) :
      Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
        (fun t => t=execWords tailSetup64 q) q :=
    fetched_trace tailSetup64 q (fast_tail_setup_fetch q hp hstatus hc)
  by_cases hg : g=0
  · by_cases hn : n=0
    · exact .done (by simp only [rowTransition64,hg,hn,ite_true])
    · simpa only [rowTransition64,hg,hn,ite_true,ite_false] using tail s (pc.trans (ite_eq_left hg)) hr code
  · let q := execWords ((row64Words.drop 38).take 2) s
    have P : s.pc=0x10628 := pc.trans (ite_eq_right hg)
    have E := vector_exit64 s
    have Q : q.pc=if n=0 then 0x10684 else 0x10630 := by
      rw [E.1,P]
      by_cases h : n=0
      · rw [ite_eq_left (hd.mpr h),ite_eq_left h]; rfl
      · rw [ite_eq_right (fun e => h (hd.mp e)),ite_eq_right h]; rfl
    have QR : q.status=s.status := by
      change (exec (.bCond .EQ 88) (execWords [0xeb08013f] s)).status=_
      exact (cond_status _ .EQ 88).trans (by rfl)
    have QC := kernel_code_same_mem s q E.2 code
    have R := fetched_trace ((row64Words.drop 38).take 2) s (fast_vector_exit_fetch s P hr code)
    apply Core.Reach.trans R
    intro u hu
    change u=q at hu
    subst u
    by_cases hn : n=0
    · exact .done (by simp only [rowTransition64,hg,hn,ite_true,ite_false,q])
    · have T := tail q (Q.trans (ite_eq_right hn)) (QR.trans hr) QC
      simpa only [rowTransition64,hg,hn,ite_false] using T

#print axioms fast_entry_reach
#print axioms fast_transition_reach
end StereoApprox.Canonical
