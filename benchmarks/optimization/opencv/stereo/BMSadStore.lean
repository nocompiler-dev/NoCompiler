import BMSadState
import NoCompiler.ISA.AArch64.Rel.VecMem
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound
namespace StereoApprox
open Arm64 NoCompiler.ISA.AArch64
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Ring write and the following two SAD loads must occupy disjoint bytes.
The condition uses modular addresses, so wrapping addresses are handled too. -/
theorem ring_store_preserves_sad (m : Arm64.Memory) (ring sad : BitVec 64)
    (incoming : BitVec 128)
    (h : ∀ i < 32, 16 ≤ (sad + BitVec.ofNat 64 i - ring).toNat) :
    (m.write128 ring incoming).read128 sad = m.read128 sad ∧
    (m.write128 ring incoming).read128 (sad + 16#64) = m.read128 (sad + 16#64) := by
  open NoCompiler.ISA.AArch64.Rel in
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [read128_readLE, read128_readLE, view_write128,
      NoCompiler.Rel.readLE_writeLE_out]
  · intro i hi; exact h i (by omega)
  · intro i hi
    have e : sad + 16#64 + BitVec.ofNat 64 i = sad + BitVec.ofNat 64 (16+i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]; exact h (16+i) (by omega)

/-- Memory effect of each actual STP instruction. -/
theorem store_mem (s t : Arm64.State) (w : BitVec 32)
    (hw : w = 0xad3fc032#32 ∨ w = 0xad3fc0b2#32)
    (hm : s.mem = t.mem) (hg : s.regs = t.regs)
    (h18 : s.readVReg128 18 = t.readVReg128 18)
    (h16 : s.readVReg128 16 = t.readVReg128 16) :
    (executeWords [w] s).mem = (executeWords [w] t).mem := by
  have hstep (u : Arm64.State) (r : BitVec 5) (hr : r = 1#5 ∨ r = 5#5) :
      (exec (.stpSimd .Q128 18 16 (.Offset (.gpr r) (-16#64))) u).mem =
      if !(u.mem.canWrite (u.regs.read r + (-16#64)) 16 &&
          u.mem.canWrite (u.regs.read r + (-16#64) + 16) 16) then u.mem else
      (u.mem.writeSimdSized .Q128 (u.regs.read r + (-16#64)) (u.readVReg128 18)).writeSimdSized .Q128
        (u.regs.read r + (-16#64) + 16) (u.readVReg128 16) := by
    rcases hr with rfl | rfl <;>
      change (if !(u.mem.canWrite _ 16 && u.mem.canWrite _ 16) then
        u.setStatus (.Exception "permission fault") else
          (u.setMem ((u.mem.writeSimdSized .Q128 _ (u.readVReg128 18)).writeSimdSized .Q128 _ (u.readVReg128 16))).advancePC).mem = _ <;>
      simp only [State.readReg64, show (1#5 == 31#5) = false by decide, show (5#5 == 31#5) = false by decide, Bool.false_eq_true, ite_false] <;> split <;> simp_all [State.setStatus, State.setMem, State.advancePC]
  rcases hw with rfl | rfl
  · change (exec (.stpSimd .Q128 18 16 (.Offset (.gpr 1) (-16#64))) s).mem = _
    rw [hstep s 1 (.inl rfl)]
    change _ = (exec (.stpSimd .Q128 18 16 (.Offset (.gpr 1) (-16#64))) t).mem
    rw [hstep t 1 (.inl rfl), hm, hg, h18, h16]
  · change (exec (.stpSimd .Q128 18 16 (.Offset (.gpr 5) (-16#64))) s).mem = _
    rw [hstep s 5 (.inr rfl)]
    change _ = (exec (.stpSimd .Q128 18 16 (.Offset (.gpr 5) (-16#64))) t).mem
    rw [hstep t 5 (.inr rfl), hm, hg, h18, h16]

/-- The complete writeback after the arithmetic window agrees on all memory,
including any aliases. The common prefix's write and LDP occur before this window. -/
theorem arithmetic_store (s : Arm64.State) (h : ArithmeticRanges s) (w : BitVec 32)
    (hw : w = 0xad3fc032#32 ∨ w = 0xad3fc0b2#32) :
    (executeWords [w] (executeWords originalArithmetic s)).mem =
      (executeWords [w] (executeWords optimizedArithmetic s)).mem := by
  apply store_mem _ _ _ hw
  · rw [original_effects s, optimized_effects s]
  · rw [original_effects s, optimized_effects s]
  · exact (arithmetic_outputs s h).1
  · exact (arithmetic_outputs s h).2

end StereoApprox
