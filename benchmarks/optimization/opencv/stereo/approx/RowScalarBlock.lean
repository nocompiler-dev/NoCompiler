import RowScalarStore

namespace StereoApprox.Row
open Arm64
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def scalar64Block := scalar64Body ++ scalar64Store
def scalar32Block := scalar32Body ++ scalar32Store

structure ScalarContract (l r : Arm64.State) : Prop where
  leftW : l.mem.canRead (l.regs.read 12) 4 = true
  leftX : l.mem.canRead (l.regs.read 10) 4 = true
  rightW : r.mem.canRead (r.regs.read 10) 4 = true
  rightX : r.mem.canRead (r.regs.read 8) 4 = true
  leftOutXY : l.mem.canWrite (l.regs.read 11+(-8#64)) 8 = true
  leftOutZ : l.mem.canWrite (l.regs.read 11) 4 = true
  rightOutX : r.mem.canWrite (r.regs.read 11+(-8#64)) 4 = true
  rightOutY : r.mem.canWrite (r.regs.read 11+(-8#64)+4#64) 4 = true
  rightOutZ : r.mem.canWrite (r.regs.read 11) 4 = true
  xEq : l.mem.read32 (l.regs.read 10) = r.mem.read32 (r.regs.read 8)
  wEq : l.mem.read32 (l.regs.read 12) = r.mem.read32 (r.regs.read 10)
  outEq : l.regs.read 11 = r.regs.read 11
  leftOne : l.readVReg64 2 = 0x3ff0000000000000
  rightOne : r.readVReg32 2 = 0x3f800000
  yWiden : l.readVReg64 0 = evalFpCvt32To64 (r.readVReg32 0)
  zWiden : l.readVReg64 1 = evalFpCvt32To64 (r.readVReg32 1)
  xRange : Numerator (r.mem.read32 (r.regs.read 8))
  wRange : Denominator (r.mem.read32 (r.regs.read 10))
  yRange : Numerator (r.readVReg32 0)
  zRange : Numerator (r.readVReg32 1)

/-- Error bound for the three actual scalar tail stores. -/
theorem scalar_block_near (l r : Arm64.State) (h : ScalarContract l r) :
    ∀ c < 3, Near ((execWords scalar64Block l).mem.read32 (l.regs.read 11+(-8#64)+BitVec.ofNat 64 (4*c)))
      ((execWords scalar32Block r).mem.read32 (r.regs.read 11+(-8#64)+BitVec.ofNat 64 (4*c))) := by
  let a := execWords scalar64Body l
  let b := execWords scalar32Body r
  have ha := scalar64_body_frame l h.leftW h.leftX
  have hb := scalar32_body_frame r h.rightW h.rightX
  have pa : a.regs.read 11 = l.regs.read 11 := by
    change (execWords scalar64Body l).regs.read 11 = _
    rw [ha.2.1]; rfl
  have pb : b.regs.read 11 = r.regs.read 11 := by
    change (execWords scalar32Body r).regs.read 11 = _
    rw [hb.2.1]; rfl
  have ma : a.mem = l.mem := ha.1
  have mb : b.mem = r.mem := hb.1
  have wa0 : a.mem.canWrite (a.regs.read 11+(-8#64)) 8 = true := by rw [ma,pa]; exact h.leftOutXY
  have wa1 : a.mem.canWrite (a.regs.read 11) 4 = true := by rw [ma,pa]; exact h.leftOutZ
  have wb0 : b.mem.canWrite (b.regs.read 11+(-8#64)) 4 = true := by rw [mb,pb]; exact h.rightOutX
  have wb1 : b.mem.canWrite (b.regs.read 11+(-8#64)+4#64) 4 = true := by rw [mb,pb]; exact h.rightOutY
  have wb2 : b.mem.canWrite (b.regs.read 11) 4 = true := by rw [mb,pb]; exact h.rightOutZ
  have ea := scalar64_store_effect a wa0 wa1
  have eb := scalar32_store_effect b wb0 wb1 wb2
  have sma := congrArg Arm64.State.mem ea
  have smb := congrArg Arm64.State.mem eb
  change (execWords scalar64Store a).mem = stored64 a at sma
  change (execWords scalar32Store b).mem = stored32 b at smb
  have la := scalar64_body_outputs l h.leftOne h.leftW h.leftX
  have rb := scalar32_body_outputs r h.rightOne h.rightW h.rightX
  have hn := scalar_coordinates_near _ _ _ _ h.xRange h.wRange h.yRange h.zRange
  intro c hc
  have xa := read_stored64 a c hc
  have xb := read_stored32 b c hc
  rw [pa] at xa
  rw [pb] at xb
  unfold scalar64Block scalar32Block
  rw [exec_append, exec_append]
  change Near ((execWords scalar64Store a).mem.read32 _) ((execWords scalar32Store b).mem.read32 _)
  rw [sma,smb,xa,xb]
  change Near (if c = 2 then a.readVReg32 3 else lane32 (a.readVReg128 4) c)
    (if c = 0 then b.readVReg32 4 else if c = 1 then b.readVReg32 5 else b.readVReg32 3)
  rw [la.1, la.2, rb.1, rb.2.1, rb.2.2, h.xEq, h.wEq, h.yWiden, h.zWiden]
  have hcase : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact hn.1
  · exact hn.2.1
  · exact hn.2.2

end StereoApprox.Row
