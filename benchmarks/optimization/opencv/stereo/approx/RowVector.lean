import RowStore

/-! Actual four-pixel projection body including both loads and interleaved
output store. The caller supplies readable inputs, writable output and the
measured FP setup. The model fixes FPCR=0 and the RNE scalar semantics. -/
namespace StereoApprox.Row
open Arm64 NoCompiler.FP
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def vector64Block := vector64Body ++ [0x4c9f4985]
def vector32Block := vector32Body ++ [0x4c9f4985]

structure VectorContract (l r : Arm64.State) : Prop where
  leftW : l.mem.canRead (l.regs.read 10) 16 = true
  leftX : l.mem.canRead (l.regs.read 11) 16 = true
  rightW : r.mem.canRead (r.regs.read 10) 16 = true
  rightX : r.mem.canRead (r.regs.read 11) 16 = true
  leftOut : l.mem.canWrite (l.regs.read 12) 48 = true
  rightOut : r.mem.canWrite (r.regs.read 12) 48 = true
  xEq : l.mem.read128 (l.regs.read 11) = r.mem.read128 (r.regs.read 11)
  wEq : l.mem.read128 (l.regs.read 10) = r.mem.read128 (r.regs.read 10)
  outEq : l.regs.read 12 = r.regs.read 12
  leftOne : l.readVReg128 2 = 0x3ff00000000000003ff0000000000000
  rightOne : r.readVReg128 2 = 0x3f8000003f8000003f8000003f800000
  yWiden : lane64 (l.readVReg128 0) 0 = evalFpCvt32To64 (lane32 (r.readVReg128 0) 0)
  zWiden : lane64 (l.readVReg128 1) 0 = evalFpCvt32To64 (lane32 (r.readVReg128 1) 0)
  xRange : ∀ i < 4, Numerator (lane32 (r.mem.read128 (r.regs.read 11)) i)
  wRange : ∀ i < 4, Denominator (lane32 (r.mem.read128 (r.regs.read 10)) i)
  yRange : Numerator (lane32 (r.readVReg128 0) 0)
  zRange : Numerator (lane32 (r.readVReg128 1) 0)

private theorem output_reg {s : Arm64.State} {c : BitVec 128 × BitVec 128 × BitVec 128}
    (h : s.readVReg128 5 = c.1 ∧ s.readVReg128 6 = c.2.1 ∧ s.readVReg128 7 = c.2.2)
    (k : Nat) (hk : k < 3) : s.readVReg128 (5#5 + BitVec.ofNat 5 k) =
      if k = 0 then c.1 else if k = 1 then c.2.1 else c.2.2 := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem output_read (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 12) 48 = true)
    (i c : Nat) (hi : i < 4) (hc : c < 3) :
    (execWords [0x4c9f4985] s).mem.read32 (s.regs.read 12 + BitVec.ofNat 64 (12*i+4*c)) =
      lane32 (s.readVReg128 (5#5+BitVec.ofNat 5 c)) i := by
  rw [vector_store_effect s h]
  exact read_stored_xyz s i c hi hc

/-- Error-bounded equivalence of all 12 stored coordinates of the actual
four-pixel blocks, including ST3's interleaved layout. -/
theorem vector_block_near (l r : Arm64.State) (h : VectorContract l r) :
    ∀ i < 4, ∀ c < 3,
      Near ((execWords vector64Block l).mem.read32 (l.regs.read 12 + BitVec.ofNat 64 (12*i+4*c)))
        ((execWords vector32Block r).mem.read32 (r.regs.read 12 + BitVec.ofNat 64 (12*i+4*c))) := by
  let a := execWords vector64Body l
  let b := execWords vector32Body r
  have ha := vector64_body_frame l h.leftW h.leftX
  have hb := vector32_body_frame r h.rightW h.rightX
  have pa : a.regs.read 12 = l.regs.read 12 := by
    change (execWords vector64Body l).regs.read 12 = _
    rw [ha.2.1]; rfl
  have pb : b.regs.read 12 = r.regs.read 12 := by
    change (execWords vector32Body r).regs.read 12 = _
    rw [hb.2.1]; rfl
  have ma : a.mem = l.mem := ha.1
  have mb : b.mem = r.mem := hb.1
  have wa : a.mem.canWrite (a.regs.read 12) 48 = true := by rw [ma,pa]; exact h.leftOut
  have wb : b.mem.canWrite (b.regs.read 12) 48 = true := by rw [mb,pb]; exact h.rightOut
  have la := vector64_body_outputs l h.leftOne h.leftW h.leftX
  have rb := vector32_body_outputs r h.rightOne h.rightW h.rightX
  have near := vector_coordinates_near (r.mem.read128 (r.regs.read 11)) (r.mem.read128 (r.regs.read 10))
    (r.readVReg128 0) (r.readVReg128 1) (l.readVReg128 0) (l.readVReg128 1)
    h.xRange h.wRange h.yRange h.zRange h.yWiden h.zWiden
  intro i hi c hc
  have la' := output_reg la c hc
  have rb' := output_reg rb c hc
  have xa := output_read a wa i c hi hc
  have xb := output_read b wb i c hi hc
  rw [pa] at xa
  rw [pb] at xb
  unfold vector64Block vector32Block
  rw [exec_append, exec_append]
  change Near ((execWords [0x4c9f4985] a).mem.read32 _) ((execWords [0x4c9f4985] b).mem.read32 _)
  rw [xa, xb, la', rb']
  rw [h.xEq, h.wEq]
  have hh := near i hi
  have hcase : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

end StereoApprox.Row
