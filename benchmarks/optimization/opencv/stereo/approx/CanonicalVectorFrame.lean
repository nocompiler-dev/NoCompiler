import RowBody

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row

/-- Register-only slices preserve memory, GPRs, SP and status, and advertise
which SIMD registers can change. PC advances by the decoded instruction bytes. -/
structure RegisterFrame (s t : Arm64.State) (changed : List (BitVec 5)) (bytes : Nat) : Prop where
  mem : t.mem = s.mem
  regs : t.regs = s.regs
  sp : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc+BitVec.ofNat 64 bytes
  live : ∀ j, j ∉ changed → t.readVReg128 j = s.readVReg128 j

theorem register_write_frame (s : Arm64.State) (rd : BitVec 5) (v : BitVec 128) (flags : BitVec 32) :
    RegisterFrame s ((s.writeVReg128 rd v).orFpsr flags).advancePC [rd] 4 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  have hn : j ≠ rd := by simpa using hj
  change (if j=rd then v else s.readVReg128 j) = _
  rw [ite_eq_right hn]

theorem register_write_frame_no_flags (s : Arm64.State) (rd : BitVec 5) (v : BitVec 128) :
    RegisterFrame s (s.writeVReg128 rd v).advancePC [rd] 4 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  have hn : j ≠ rd := by simpa using hj
  change (if j=rd then v else s.readVReg128 j) = _
  rw [ite_eq_right hn]

/-- Compose decoded straight-line register-only instructions. The instruction
list and the destination list originate from the same word/register pairs. -/
theorem register_frame_seq (l : List (BitVec 32 × BitVec 5)) (s : Arm64.State)
    (h : ∀ w ∈ l, ∀ a, RegisterFrame a (execWords [w.1] a) [w.2] 4) :
    RegisterFrame s (execWords (l.map Prod.fst) s) (l.map Prod.snd) (4*l.length) := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,by simp [execWords],fun _ _ => rfl⟩
  | cons w ws ih =>
    let t := execWords [w.1] s
    have A := h w (by simp) s
    have B := ih t (fun w hw a => h w (by simp [hw]) a)
    have he : execWords ((w::ws).map Prod.fst) s = execWords (ws.map Prod.fst) t := by
      change execWords ([w.1] ++ ws.map Prod.fst) s = _
      rw [exec_append]
    rw [he]
    refine ⟨B.mem.trans A.mem,B.regs.trans A.regs,B.sp.trans A.sp,B.status.trans A.status,?_,?_⟩
    · rw [B.pc,A.pc,BitVec.add_assoc,← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp; omega)
    · intro j hj
      have hj' : j ≠ w.2 ∧ j ∉ ws.map Prod.snd := by simpa using hj
      exact (B.live j hj'.2).trans (A.live j (by simpa using hj'.1))

end StereoApprox.Canonical
