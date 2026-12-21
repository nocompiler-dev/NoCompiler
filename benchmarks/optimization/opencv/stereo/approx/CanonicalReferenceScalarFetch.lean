import CanonicalRun
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def SequentialFrame (s t : State) (n : Nat) : Prop :=
  t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*n) ∧ t.regs=s.regs

private theorem sequential_frame_words (ws : List (BitVec 32)) (s : State)
    (h : ∀ w ∈ ws, ∀ q, SequentialFrame q (execWords [w] q) 1) :
    SequentialFrame s (execWords ws s) ws.length := by
  induction ws generalizing s with
  | nil => exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,rfl⟩
  | cons w ws ih =>
    let q := execWords [w] s
    have A := h w (by simp) s
    have B := ih q (fun v hv r => h v (by simp [hv]) r)
    change SequentialFrame s (execWords ws q) (ws.length+1)
    refine ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans ?_,B.2.2.2.trans A.2.2.2⟩
    rw [A.2.2.1,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega

private theorem standard_scalar_pure_word (w : BitVec 32)
    (hw : w∈(standardScalarWords.drop 1).take 34) (s : State) :
    SequentialFrame s (execWords [w] s) 1 := by
  rw [show (standardScalarWords.drop 1).take 34=[
    0x1e22c35a,0x1e63015b,0x1f5b203c,0x1f40705c,0x1f5b20bd,0x1f5a707c,0x1f4074dd,
    0x1f5b223e,0x1f5a74fd,0x1f407a5e,0x1f5a7a7e,0x1e7c289c,0x1f5b22bb,0x1f406edb,
    0x1e7d2a1d,0x1f5a6efb,0x1e7b2b1b,0x1e7e2a9e,0x1e62439c,0x1e6243bd,0x1e6243de,
    0x1e7b193b,0x1e22c39c,0x1e7c0b7c,0x1e22c3bd,0x1e7d0b7d,0x1e62439c,0x1e22c3de,
    0x1e7e0b7b,0x1e62437b,0x7ef9d75a,0x9e67021e,0x1e6243bd,0x1e7e2340] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst w <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem standard_scalar_load_frame (s : State)
    (h : s.mem.canRead (scalarInputAddr s) 4=true) :
    SequentialFrame s (execWords [0xbc6a793a] s) 1 := by
  have E : execWords [0xbc6a793a] s=(s.writeVReg32 26 (s.mem.read32 (scalarInputAddr s))).advancePC := by
    change (if !(s.mem.canRead (scalarInputAddr s) 4) then s.setStatus (.Exception "permission fault") else
      (s.writeVReg32 26 (s.mem.read32 (scalarInputAddr s))).advancePC)=_
    simp [h]
  rw [E]; exact ⟨rfl,rfl,rfl,rfl⟩

/-- Every measured scalar prefix before the first output store. -/
theorem standard_scalar_prefix_frame (s : State) (h : s.mem.canRead (scalarInputAddr s) 4=true)
    (j : Fin 36) : SequentialFrame s (execWords (standardScalarWords.take j.val) s) j.val := by
  by_cases hz : j.val=0
  · rw [hz]; exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,rfl⟩
  · let a := execWords [0xbc6a793a] s
    let ws := ((standardScalarWords.drop 1).take 34).take (j.val-1)
    have L : ws.length=j.val-1 := by
      unfold ws
      simp [standardScalarWords]
      have := j.isLt
      omega
    have E : standardScalarWords.take j.val=[0xbc6a793a]++ws := by
      have J : j.val=1+(j.val-1) := by omega
      conv => lhs; rw [J]
      change (0xbc6a793a :: standardScalarWords.drop 1).take (1+(j.val-1))=_
      simp only [Nat.one_add,List.take_succ_cons,List.singleton_append]
      unfold ws
      rw [List.take_take]
      congr 2
      have := j.isLt
      omega
    have A := standard_scalar_load_frame s h
    have B := sequential_frame_words ws a (fun w hw q => standard_scalar_pure_word w (List.mem_of_mem_take hw) q)
    rw [E,exec_append]
    refine ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans ?_,B.2.2.2.trans A.2.2.2⟩
    rw [A.2.2.1,L]
    have J : 4*j.val=4+4*(j.val-1) := by omega
    rw [J,BitVec.ofNat_add]
    bv_omega

end StereoApprox.Canonical
