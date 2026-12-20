import RowLoops

namespace StereoApprox.Row
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reg_write (f : RegFile) (r d : BitVec 5) (v : BitVec 64) :
    (f.write d v).read r = if r=d then v else f.read r := rfl

theorem vector64_preserved_reg (s : Arm64.State) (r : BitVec 5)
    (hr : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true) :
    (vectorLeft s).regs.read r = s.regs.read r := by
  unfold vectorLeft vector64Iteration
  rw [exec_append,vector64_control_effect]
  have H := vector64_block_frame s hw hx ho
  unfold countedResult
  change ((execWords vector64Block s).regs.write 13 _).read r = _
  rw [reg_write,ite_eq_right hr.2.2.2,H.regs,reg_write,ite_eq_right hr.2.2.1,
    reg_write,ite_eq_right hr.2.1,reg_write,ite_eq_right hr.1]

theorem vector32_preserved_reg (s : Arm64.State) (r : BitVec 5)
    (hr : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true) :
    (vectorRight s).regs.read r = s.regs.read r := by
  unfold vectorRight vector32Iteration
  rw [exec_append,vector32_control_effect]
  have H := vector32_block_frame s hw hx ho
  unfold countedResult
  change ((execWords vector32Block s).regs.write 13 _).read r = _
  rw [reg_write,ite_eq_right hr.2.2.2,H.regs,reg_write,ite_eq_right hr.2.2.1,
    reg_write,ite_eq_right hr.2.1,reg_write,ite_eq_right hr.1]

/-- ABI pointers, original count and vector-prefix count survive every
iteration, including the last. This enables the measured scalar setup. -/
theorem vector_preserved_regs (n : Nat) (l r : Arm64.State)
    (h : Admitted vectorLeft vectorRight VectorContract n l r) (j : BitVec 5)
    (hj : j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 13) :
    (runN vectorLeft n l).regs.read j = l.regs.read j ∧
    (runN vectorRight n r).regs.read j = r.regs.read j := by
  induction n generalizing l r with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have H := ih _ _ h.2
    exact ⟨H.1.trans (vector64_preserved_reg l j hj h.1.leftW h.1.leftX h.1.leftOut),
      H.2.trans (vector32_preserved_reg r j hj h.1.rightW h.1.rightX h.1.rightOut)⟩

end StereoApprox.Row
