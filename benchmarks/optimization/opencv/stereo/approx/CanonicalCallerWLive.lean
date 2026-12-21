import CanonicalCallerWDispatch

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
    s.readVReg128 8, s.readVReg128 13, s.readVReg128 14,
    s.regs.read 20, s.readVReg128 9, s.readVReg128 10, s.readVReg128 11, s.readVReg128 12, s.regs.read 27)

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

def wPreparationOtherWords := callerVectorGuardWords ++ callerVectorTailWords ++
    callerWDispatchWords ++ callerWSmallWords ++ callerWVectorSetupWords ++ callerScalarSetupWords

private theorem w_other_live_word (s : State) (w : BitVec 32)
    (hw : w∈wPreparationOtherWords) : wLive (execWords [w] s)=wLive s := by
  rw [show wPreparationOtherWords=[0x6d7f8d62, 0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3, 0xad3f8d82, 0xf10021ad, 0x9100818c, 0x9100416b, 0x54fffba1, 0xeb09015f, 0x540002e0, 0x2a0303e9, 0x7100207f, 0x540000c2, 0xaa1f03ea, 0x14000032, 0xa9472beb, 0x9b1c296b, 0x927d6d2a, 0x9100216b, 0x4e080401, 0xf94027ec, 0xaa0a03ed, 0xad414bf3, 0xa94733eb, 0x9b1c7d6b, 0x8b0a056b, 0x8b0b018b, 0x8b0a0aec, 0xcb0a0129, 0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w
  all_goals try rfl
  · change wLive (if !(s.mem.canRead (s.regs.read 11+(-8#64)) 8 &&
        s.mem.canRead (s.regs.read 11+(-8#64)+8#64) 8) then _ else _)=_
    split <;> rfl
  · change wLive (if !(s.mem.canWrite (s.regs.read 12+(-16#64)) 16 &&
        s.mem.canWrite (s.regs.read 12+(-16#64)+16#64) 16) then _ else _)=_
    split <;> rfl
  · change wLive (if !s.pstate.z then s.setPC (s.pc+(-140#64)) else s.advancePC)=_
    cases s.pstate.z <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,wLive,State.setPC,State.advancePC,State.readVReg128]
  · change wLive (if s.pstate.z then s.setPC (s.pc+92#64) else s.advancePC)=_
    cases s.pstate.z <;> simp only [Bool.false_eq_true,ite_true,ite_false,wLive,State.setPC,State.advancePC,State.readVReg128]
  · change wLive (if s.pstate.c then s.setPC (s.pc+24#64) else s.advancePC)=_
    cases s.pstate.c <;> simp only [Bool.false_eq_true,ite_true,ite_false,wLive,State.setPC,State.advancePC,State.readVReg128]
  · change wLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · change wLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+72#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · change wLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+32#64) 16 && s.mem.canRead (s.sp+32#64+16#64) 16) then _ else _)=_
    split <;> try rfl
    split <;> rfl
  · change wLive (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _)=_
    split <;> try rfl
    split <;> rfl

theorem w_other_live_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈wPreparationOtherWords) :
    wLive (execWords ws s)=wLive s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change wLive (execWords ws (execWords [w] s))=_
    exact (ih (execWords [w] s) (fun v hv => h v (by simp [hv]))).trans
      (w_other_live_word s w (h w (by simp)))

private theorem w_vector_loop_live (s : State) (n : Nat) :
    wLive (runN wVectorStep n s)=wLive s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change wLive (runN wVectorStep n (wVectorStep s))=_
    exact (ih (wVectorStep s)).trans (w_other_live_slice s _ (fun w hw => by
      unfold wPreparationOtherWords
      simp [List.mem_append, hw]))

theorem w_preparation_live (s : State) (width : Nat) :
    wLive (wPreparation width s)=wLive s := by
  let d := execWords callerWDispatchWords s
  have D := w_other_live_slice s callerWDispatchWords (fun w hw => by
    unfold wPreparationOtherWords
    simp [List.mem_append, hw])
  have S (q : State) := w_other_live_slice q callerScalarSetupWords (fun w hw => by
    unfold wPreparationOtherWords
    simp [List.mem_append, hw])
  have T (q : State) := w_other_live_slice q callerVectorTailWords (fun w hw => by
    unfold wPreparationOtherWords
    simp [List.mem_append, hw])
  unfold wPreparation
  by_cases small : width<8
  · rw [ite_eq_left small]
    let a := execWords callerWSmallWords d
    have A := w_other_live_slice d callerWSmallWords (fun w hw => by
      unfold wPreparationOtherWords
      simp [List.mem_append, hw])
    exact (w_scalar_loop_live (execWords callerScalarSetupWords a) width).trans
      ((S a).trans (A.trans D))
  · rw [ite_eq_right small]
    let a := execWords callerWVectorSetupWords d
    let b := runN wVectorStep (width/8) a
    have A := w_other_live_slice d callerWVectorSetupWords (fun w hw => by
      unfold wPreparationOtherWords
      simp [List.mem_append, hw])
    have B := (w_vector_loop_live a (width/8)).trans (A.trans D)
    by_cases whole : width%8=0
    · rw [ite_eq_left whole]
      exact (T b).trans B
    · rw [ite_eq_right whole]
      have E : wTailEntry b=execWords callerScalarSetupWords (execWords callerVectorTailWords b) := rfl
      rw [E]
      exact (w_scalar_loop_live _ (width%8)).trans ((S _).trans ((T b).trans B))

#print axioms w_scalar_loop_live
#print axioms w_preparation_live
end StereoApprox.Canonical
