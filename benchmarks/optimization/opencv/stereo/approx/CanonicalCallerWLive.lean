import CanonicalCallerWLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Registers used by the measured Y setup, kernel call and fallback that
must survive denominator preparation. -/
def wLive (s : State) :=
  (s.sp, s.regs.read 3, s.regs.read 8, s.regs.read 19,
    s.regs.read 21, s.regs.read 22, s.regs.read 23, s.regs.read 25,
    s.regs.read 26, s.regs.read 28, s.regs.read 29,
    s.readVReg128 8, s.readVReg128 13, s.readVReg128 14)

private theorem w_scalar_live_word (s : State) (w : BitVec 32)
    (hw : w∈callerScalarGuardWords) :
    wLive (execWords [w] s)=wLive s := by
  rw [show callerScalarGuardWords=[0x78c0256a,0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21,0xbc004581,0xf1000529,0x54fffea1] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w
  all_goals try rfl
  · by_cases H : s.mem.canRead (s.regs.read 11) 2=true
    · rw [caller_w_load s H]; rfl
    · change wLive (if !(s.mem.canRead (s.regs.read 11) 2) then s.setStatus (.Exception "permission fault") else _)=_
      rw [show s.mem.canRead (s.regs.read 11) 2=false from Bool.eq_false_iff.mpr H]
      rfl
  · change wLive (if !s.pstate.z then _ else _)=_
    cases s.pstate.z <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;> rfl
  · by_cases H : s.mem.canWrite (s.regs.read 12) 4=true
    · rw [caller_w_store s H]; rfl
    · change wLive (if !(s.mem.canWrite (s.regs.read 12) 4) then s.setStatus (.Exception "permission fault") else _)=_
      rw [show s.mem.canWrite (s.regs.read 12) 4=false from Bool.eq_false_iff.mpr H]
      rfl
  · change wLive (if !s.pstate.z then s.setPC (s.pc+(-44#64)) else s.advancePC)=_
    cases s.pstate.z <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,wLive,State.setPC,State.advancePC,State.readVReg128]

theorem w_scalar_live_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈callerScalarGuardWords) :
    wLive (execWords ws s)=wLive s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change wLive (execWords ws (execWords [w] s))=_
    exact (ih (execWords [w] s) (fun v hv => h v (by simp [hv]))).trans
      (w_scalar_live_word s w (h w (by simp)))

theorem w_scalar_loop_live (s : State) (n : Nat) :
    wLive (runN wStep n s)=wLive s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change wLive (runN wStep n (wStep s))=_
    exact (ih (wStep s)).trans (w_scalar_live_slice s _ (fun _ h => h))

#print axioms w_scalar_loop_live
end StereoApprox.Canonical
