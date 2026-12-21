import CanonicalMath
import RowScalarBlock

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Exact coordinate semantics for the four-pixel measured FP64 body. -/
theorem fast_vector_store (s : Arm64.State) (yf zf : BitVec 32)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true)
    (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true)
    (hone : s.readVReg128 2 = 0x3ff00000000000003ff0000000000000)
    (hy : lane64 (s.readVReg128 0) 0 = evalFpCvt32To64 yf)
    (hz : lane64 (s.readVReg128 1) 0 = evalFpCvt32To64 zf) :
    ∀ i < 4, ∀ c < 3,
      (execWords vector64Block s).mem.read32 (s.regs.read 12+BitVec.ofNat 64 (12*i+4*c)) =
      specializedCoordinate (if c=0 then lane32 (s.mem.read128 (s.regs.read 11)) i else if c=1 then yf else zf)
        (lane32 (s.mem.read128 (s.regs.read 10)) i) := by
  let a := execWords vector64Body s
  have ha := vector64_body_frame s hw hx
  have pa : a.regs.read 12 = s.regs.read 12 := by
    change (execWords vector64Body s).regs.read 12 = _
    rw [ha.2.1]; rfl
  have ma : a.mem = s.mem := ha.1
  have wa : a.mem.canWrite (a.regs.read 12) 48 = true := by rw [ma,pa]; exact ho
  have la := vector64_body_outputs s hone hw hx
  intro i hi c hc
  have store := read_stored_xyz a i c hi hc
  rw [pa] at store
  have lanes := coordinates64_lane (s.mem.read128 (s.regs.read 11)) (s.mem.read128 (s.regs.read 10))
    (s.readVReg128 0) (s.readVReg128 1) yf zf i hi hy hz
  unfold vector64Block
  rw [exec_append]
  change (execWords [0x4c9f4985] a).mem.read32 _ = _
  rw [vector_store_effect a wa]
  change (storedXYZ a).read32 _ = _
  rw [store]
  have hcase : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hcase with rfl | rfl | rfl
  · change lane32 (a.readVReg128 5) i = _
    rw [la.1]; exact lanes.1
  · change lane32 (a.readVReg128 6) i = _
    rw [la.2.1]; exact lanes.2.1
  · change lane32 (a.readVReg128 7) i = _
    rw [la.2.2]; exact lanes.2.2

/-- Exact coordinate semantics for the measured FP64 scalar tail. Its X/Y
multiply order is reversed relative to the vector loop, so that order is
retained in this theorem. -/
theorem fast_scalar_store (s : Arm64.State) (yf zf : BitVec 32)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true)
    (hx : s.mem.canRead (s.regs.read 10) 4 = true)
    (ho0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true)
    (ho1 : s.mem.canWrite (s.regs.read 11) 4 = true)
    (hone : s.readVReg64 2 = 0x3ff0000000000000)
    (hy : s.readVReg64 0 = evalFpCvt32To64 yf)
    (hz : s.readVReg64 1 = evalFpCvt32To64 zf) :
    ∀ c < 3,
      (execWords scalar64Block s).mem.read32 (s.regs.read 11+(-8#64)+BitVec.ofNat 64 (4*c)) =
      StereoApprox.project64to32Ordered (c=2) (if c=0 then s.mem.read32 (s.regs.read 10) else if c=1 then yf else zf)
        (s.mem.read32 (s.regs.read 12)) := by
  let a := execWords scalar64Body s
  have ha := scalar64_body_frame s hw hx
  have pa : a.regs.read 11 = s.regs.read 11 := by
    change (execWords scalar64Body s).regs.read 11 = _
    rw [ha.2.1]; rfl
  have ma : a.mem = s.mem := ha.1
  have wa0 : a.mem.canWrite (a.regs.read 11+(-8#64)) 8 = true := by rw [ma,pa]; exact ho0
  have wa1 : a.mem.canWrite (a.regs.read 11) 4 = true := by rw [ma,pa]; exact ho1
  have ea := scalar64_store_effect a wa0 wa1
  have sma := congrArg Arm64.State.mem ea
  change (execWords scalar64Store a).mem = stored64 a at sma
  have la := scalar64_body_outputs s hone hw hx
  intro c hc
  have xa := read_stored64 a c hc
  rw [pa] at xa
  unfold scalar64Block
  rw [exec_append]
  change (execWords scalar64Store a).mem.read32 _ = _
  rw [sma,xa]
  change (if c=2 then a.readVReg32 3 else lane32 (a.readVReg128 4) c) = _
  rw [la.1,la.2,hy,hz]
  have hcase : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact (scalar64_XY_lanes _ _ _).1
  · exact (scalar64_XY_lanes _ _ _).2
  · exact scalar64_Z_lane _ _

end StereoApprox.Canonical
