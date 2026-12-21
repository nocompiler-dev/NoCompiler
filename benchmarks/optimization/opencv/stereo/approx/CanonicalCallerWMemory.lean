import CanonicalCallerWLive
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem mono128 (m : Memory) (p : BitVec 64) (v : BitVec 128) :
    Typed.MemMono m (m.write128 p v) := by
  unfold Memory.write128
  exact Typed.MemMono.trans (Typed.memMono_writeSized m .X64 p (v.extractLsb' 0 64))
    (Typed.memMono_writeSized _ .X64 _ _)

private theorem w_scalar_mono_word (s : State) (w : BitVec 32)
    (hw : w∈callerScalarGuardWords) :
    Typed.MemMono s.mem (execWords [w] s).mem := by
  rw [show callerScalarGuardWords=[0x78c0256a,0x5100414d,0x1e230141,0x1e630142,0x1e290821,0x1e622000,0x12003daa,0x7a541142,0x1e2a3c21,0xbc004581,0xf1000529,0x54fffea1] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w
  all_goals try exact Typed.MemMono.refl s.mem
  · by_cases H : s.mem.canRead (s.regs.read 11) 2=true
    · rw [caller_w_load s H]; exact Typed.MemMono.refl s.mem
    · change Typed.MemMono s.mem (State.mem (if !(s.mem.canRead (s.regs.read 11) 2) then s.setStatus (.Exception "permission fault") else _))
      rw [show s.mem.canRead (s.regs.read 11) 2=false from Bool.eq_false_iff.mpr H]
      exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.pstate.z then _ else _))
    cases s.pstate.z <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;> exact Typed.MemMono.refl s.mem
  · by_cases H : s.mem.canWrite (s.regs.read 12) 4=true
    · rw [caller_w_store s H]
      change Typed.MemMono s.mem (s.mem.write32 (s.regs.read 12) (s.readVReg32 1))
      simpa only [Memory.writeSized,show ∀ v : BitVec 32, (v.zeroExtend 64).truncate 32=v by intro v; simp] using
        Typed.memMono_writeSized s.mem .W32 (s.regs.read 12) ((s.readVReg32 1).zeroExtend 64)
    · change Typed.MemMono s.mem (State.mem (if !(s.mem.canWrite (s.regs.read 12) 4) then s.setStatus (.Exception "permission fault") else _))
      rw [show s.mem.canWrite (s.regs.read 12) 4=false from Bool.eq_false_iff.mpr H]
      exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.pstate.z then s.setPC (s.pc+(-44#64)) else s.advancePC))
    cases s.pstate.z <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,State.setPC,State.advancePC] <;> exact Typed.MemMono.refl s.mem

private theorem w_other_mono_word (s : State) (w : BitVec 32)
    (hw : w∈wPreparationOtherWords) : Typed.MemMono s.mem (execWords [w] s).mem := by
  rw [show wPreparationOtherWords=[0x6d7f8d62, 0x0f10a444, 0x0f10a465, 0x2f20a486, 0x6e61d8c6, 0x6f20a487, 0x6e61d8e7, 0x2f20a4b0, 0x6e61da10, 0x6f20a4b1, 0x6e61da31, 0x6e21d884, 0x6e21d8a5, 0x4e67e427, 0x4e66e426, 0x4e71e431, 0x4e70e430, 0x0e6b8442, 0x0e6b8463, 0x2e623582, 0x2e633583, 0x4e8718c6, 0x4e911a07, 0x0f10a442, 0x6e32dc84, 0x0f10a463, 0x6e32dca5, 0x4e661c42, 0x6e731c82, 0x4e671c63, 0x6e731ca3, 0xad3f8d82, 0xf10021ad, 0x9100818c, 0x9100416b, 0x54fffba1, 0xeb09015f, 0x540002e0, 0x2a0303e9, 0x7100207f, 0x540000c2, 0xaa1f03ea, 0x14000032, 0xa9472beb, 0x9b1c296b, 0x927d6d2a, 0x9100216b, 0x4e080401, 0xf94027ec, 0xaa0a03ed, 0xad414bf3, 0xa94733eb, 0x9b1c7d6b, 0x8b0a056b, 0x8b0b018b, 0x8b0a0aec, 0xcb0a0129, 0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst w
  all_goals try exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !(s.mem.canRead (s.regs.read 11+(-8#64)) 8 &&
        s.mem.canRead (s.regs.read 11+(-8#64)+8#64) 8) then _ else _))
    split <;> exact Typed.MemMono.refl s.mem
  · by_cases h0 : s.mem.canWrite (s.regs.read 12-16#64) 16=true
    · by_cases h1 : s.mem.canWrite (s.regs.read 12) 16=true
      · have E : (execWords [0xad3f8d82] s).mem =
          (s.mem.write128 (s.regs.read 12-16#64) (s.readVReg128 2)).write128
              (s.regs.read 12) (s.readVReg128 3) :=
          congrArg State.mem (w_vector_store s h0 h1)
        rw [E]
        exact Typed.MemMono.trans (mono128 s.mem (s.regs.read 12-16#64) (s.readVReg128 2))
          (mono128 (s.mem.write128 (s.regs.read 12-16#64) (s.readVReg128 2)) (s.regs.read 12) (s.readVReg128 3))
      · change Typed.MemMono s.mem (State.mem (if !(s.mem.canWrite (s.regs.read 12+(-16#64)) 16 &&
          s.mem.canWrite (s.regs.read 12+(-16#64)+16#64) 16) then _ else _))
        rw [show ∀ a : BitVec 64, a+(-16#64)+16#64=a by intro a; bv_omega,
          show s.mem.canWrite (s.regs.read 12) 16=false from Bool.eq_false_iff.mpr h1]
        simp only [Bool.and_false,Bool.not_false,ite_true]
        exact Typed.MemMono.refl s.mem
    · change Typed.MemMono s.mem (State.mem (if !(s.mem.canWrite (s.regs.read 12+(-16#64)) 16 &&
        s.mem.canWrite (s.regs.read 12+(-16#64)+16#64) 16) then _ else _))
      rw [show ∀ a : BitVec 64, a+(-16#64)=a-16#64 by intro a; bv_omega,
        show s.mem.canWrite (s.regs.read 12-16#64) 16=false from Bool.eq_false_iff.mpr h0]
      exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.pstate.z then s.setPC (s.pc+(-140#64)) else s.advancePC))
    cases s.pstate.z <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,State.setPC,State.advancePC] <;> exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if s.pstate.z then s.setPC (s.pc+92#64) else s.advancePC))
    cases s.pstate.z <;> simp only [Bool.false_eq_true,ite_true,ite_false,State.setPC,State.advancePC] <;> exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if s.pstate.c then s.setPC (s.pc+24#64) else s.advancePC))
    cases s.pstate.c <;> simp only [Bool.false_eq_true,ite_true,ite_false,State.setPC,State.advancePC] <;> exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _))
    split <;> try exact Typed.MemMono.refl s.mem
    split <;> exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+72#64) 8) then _ else _))
    split <;> try exact Typed.MemMono.refl s.mem
    split <;> exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+32#64) 16 && s.mem.canRead (s.sp+32#64+16#64) 16) then _ else _))
    split <;> try exact Typed.MemMono.refl s.mem
    split <;> exact Typed.MemMono.refl s.mem
  · change Typed.MemMono s.mem (State.mem (if !s.spAligned then _ else if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then _ else _))
    split <;> try exact Typed.MemMono.refl s.mem
    split <;> exact Typed.MemMono.refl s.mem


private theorem w_scalar_mono_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈callerScalarGuardWords) :
    Typed.MemMono s.mem (execWords ws s).mem := by
  induction ws generalizing s with
  | nil => exact Typed.MemMono.refl _
  | cons w ws ih =>
    change Typed.MemMono s.mem (execWords ws (execWords [w] s)).mem
    exact (w_scalar_mono_word s w (h w (by simp))).trans
      (ih (execWords [w] s) (fun v hv => h v (by simp [hv])))

private theorem w_scalar_loop_mono (s : State) (n : Nat) :
    Typed.MemMono s.mem (runN wStep n s).mem := by
  induction n generalizing s with
  | zero => exact Typed.MemMono.refl _
  | succ n ih =>
    change Typed.MemMono s.mem (runN wStep n (wStep s)).mem
    exact (w_scalar_mono_slice s _ (fun _ h => h)).trans (ih (wStep s))

private theorem w_other_mono_slice (s : State) (ws : List (BitVec 32))
    (h : ∀ w∈ws,w∈wPreparationOtherWords) :
    Typed.MemMono s.mem (execWords ws s).mem := by
  induction ws generalizing s with
  | nil => exact Typed.MemMono.refl _
  | cons w ws ih =>
    change Typed.MemMono s.mem (execWords ws (execWords [w] s)).mem
    exact (w_other_mono_word s w (h w (by simp))).trans
      (ih (execWords [w] s) (fun v hv => h v (by simp [hv])))

private theorem w_vector_loop_mono (s : State) (n : Nat) :
    Typed.MemMono s.mem (runN wVectorStep n s).mem := by
  induction n generalizing s with
  | zero => exact Typed.MemMono.refl _
  | succ n ih =>
    change Typed.MemMono s.mem (runN wVectorStep n (wVectorStep s)).mem
    exact (w_other_mono_slice s _ (fun w hw => by
      unfold wPreparationOtherWords
      simp [List.mem_append, hw])).trans (ih (wVectorStep s))

theorem w_preparation_mono (s : State) (width : Nat) :
    Typed.MemMono s.mem (wPreparation width s).mem := by
  let d := execWords callerWDispatchWords s
  have D := w_other_mono_slice s callerWDispatchWords (fun w hw => by
    unfold wPreparationOtherWords
    simp [List.mem_append, hw])
  have S (q : State) := w_other_mono_slice q callerScalarSetupWords (fun w hw => by
    unfold wPreparationOtherWords
    simp [List.mem_append, hw])
  have T (q : State) := w_other_mono_slice q callerVectorTailWords (fun w hw => by
    unfold wPreparationOtherWords
    simp [List.mem_append, hw])
  unfold wPreparation
  by_cases small : width<8
  · rw [ite_eq_left small]
    let a := execWords callerWSmallWords d
    have A := w_other_mono_slice d callerWSmallWords (fun w hw => by
      unfold wPreparationOtherWords
      simp [List.mem_append, hw])
    exact D.trans (A.trans ((S a).trans (w_scalar_loop_mono (execWords callerScalarSetupWords a) width)))
  · rw [ite_eq_right small]
    let a := execWords callerWVectorSetupWords d
    let b := runN wVectorStep (width/8) a
    have A := w_other_mono_slice d callerWVectorSetupWords (fun w hw => by
      unfold wPreparationOtherWords
      simp [List.mem_append, hw])
    have B := D.trans (A.trans (w_vector_loop_mono a (width/8)))
    by_cases whole : width%8=0
    · rw [ite_eq_left whole]
      exact B.trans (T b)
    · rw [ite_eq_right whole]
      have E : wTailEntry b=execWords callerScalarSetupWords (execWords callerVectorTailWords b) := rfl
      rw [E]
      exact B.trans ((T b).trans ((S _).trans (w_scalar_loop_mono _ (width%8))))

#print axioms w_preparation_mono
end StereoApprox.Canonical
