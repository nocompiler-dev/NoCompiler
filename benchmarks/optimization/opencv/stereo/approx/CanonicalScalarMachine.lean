import CanonicalScalarPost
import CanonicalPixel

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Register and memory relation at the actual standard scalar loop head. Q
coefficients are binary64, the input row holds the previously converted
binary32 disparity, X11 points to the middle coordinate of the output. -/
structure StandardScalarHead (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536) : Prop where
  inputReadable : s.mem.canRead (scalarInputAddr s) 4 = true
  inputBits : s.mem.read32 (scalarInputAddr s) = disparity32 (BitVec.ofNat 16 d.val)
  index : s.regs.read 10 = BitVec.ofNat 64 x.val
  y : s.readVReg64 0 = index64 y.val
  q0 : s.readVReg64 8 = 0
  one : s.readVReg64 9 = 0x3ff0000000000000
  q00 : s.readVReg64 1 = 0x3ff0000000000000
  q01 : s.readVReg64 2 = 0
  q02 : s.readVReg64 3 = 0
  q03 : s.readVReg64 4 = center64 width.val
  q10 : s.readVReg64 5 = 0
  q11 : s.readVReg64 6 = 0x3ff0000000000000
  q12 : s.readVReg64 7 = 0
  q13 : s.readVReg64 16 = center64 height.val
  q20 : s.readVReg64 17 = 0
  q21 : s.readVReg64 18 = 0
  q22 : s.readVReg64 19 = 0
  q23 : s.readVReg64 20 = 0x408f400000000000
  q30 : s.readVReg64 21 = 0
  q31 : s.readVReg64 22 = 0
  q32 : s.readVReg64 23 = 0x4024000000000000
  q33 : s.readVReg64 24 = 0
  minimum : s.readVReg64 25 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
  epsilon : s.regs.read 16 = epsilon64
  bigZ : (s.regs.read 17).truncate 32 = 0x461c4000
  outX : s.mem.canWrite (scalarOutBase s) 4 = true
  outY : s.mem.canWrite (s.regs.read 11) 4 = true
  outZ : s.mem.canWrite (s.regs.read 11+4#64) 4 = true

def standardScalarBlock := standardScalarWords.take 39

theorem scalar_block_measured : standardScalarBlock =
    scalarInputWords ++ dotWords ++ scaleWords ++ minimumCompareWords ++ standardScalarStoreWords := by decide

private theorem preserve64 (s t : Arm64.State) (j : BitVec 5)
    (h : t.readVReg128 j = s.readVReg128 j) : t.readVReg64 j = s.readVReg64 j :=
  congrArg (fun v : BitVec 128 => v.truncate 64) h

/-- Actual decoded scalar iteration through its three output stores. The
input contract is the canonical Q at the loop head. Control is composed
separately. The equation is exact even for invalid and zero disparity. -/
theorem standard_scalar_block_pixel (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536)
    (h : StandardScalarHead s width height x y d m) :
    let f := execWords standardScalarBlock s
    let p := standardPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
    (∀ c < 3, f.mem.read32 (scalarOutBase s+BitVec.ofNat 64 (4*c)) =
      if c=0 then p.1 else if c=1 then p.2.1 else p.2.2) ∧ f.regs = s.regs ∧ f.status = s.status ∧ f.pc = s.pc+156#64 ∧
      (∀ a, 12 ≤ (a-scalarOutBase s).toNat → f.mem.read8 a = s.mem.read8 a) := by
  let a := execWords scalarInputWords s
  let b := execWords dotWords a
  let t := execWords scaleWords b
  let u := execWords minimumCompareWords t
  let f := execWords standardScalarStoreWords u
  have A := scalar_input s h.inputReadable
  have B := dot_frame a
  have T := scale_frame b
  have U := scalar_compare t
  have alive (j : BitVec 5) (h26 : j ≠ 26) (h27 : j ≠ 27) : a.readVReg64 j = s.readVReg64 j :=
    preserve64 s a j (A.2.2.2.2.2 j h26 h27)
  have blive (j : BitVec 5) (h27 : j ≠ 27) (h28 : j ≠ 28) (h29 : j ≠ 29) (h30 : j ≠ 30) : b.readVReg64 j = a.readVReg64 j :=
    preserve64 a b j (B.2.2.2 j h27 h28 h29 h30)
  have tlive (j : BitVec 5) (h27 : j ≠ 27) (h28 : j ≠ 28) (h29 : j ≠ 29) (h30 : j ≠ 30) : t.readVReg64 j = b.readVReg64 j :=
    preserve64 b t j (T.2.2.2 j h27 h28 h29 h30)
  have ax : a.readVReg64 27 = index64 x.val := by
    rw [A.2.1,h.index]
    unfold index64
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show x.val < 2^32 by omega)]
  have ad : a.readVReg64 26 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val)) := by rw [A.1,h.inputBits]
  have dots := standard_scalar_dot a
  dsimp only at dots
  change b.readVReg64 28 = _ ∧ b.readVReg64 29 = _ ∧ b.readVReg64 30 = _ ∧ b.readVReg64 27 = _ at dots
  rw [ax,ad] at dots
  rw [alive 0 (by decide) (by decide), alive 8 (by decide) (by decide), alive 1 (by decide) (by decide), alive 2 (by decide) (by decide), alive 3 (by decide) (by decide), alive 4 (by decide) (by decide), alive 5 (by decide) (by decide), alive 6 (by decide) (by decide), alive 7 (by decide) (by decide), alive 16 (by decide) (by decide), alive 17 (by decide) (by decide), alive 18 (by decide) (by decide), alive 19 (by decide) (by decide), alive 20 (by decide) (by decide), alive 21 (by decide) (by decide), alive 22 (by decide) (by decide), alive 23 (by decide) (by decide), alive 24 (by decide) (by decide)] at dots
  rw [h.y,h.q0,h.q00,h.q01,h.q02,h.q03,h.q10,h.q11,h.q12,h.q13,
    h.q20,h.q21,h.q22,h.q23,h.q30,h.q31,h.q32,h.q33] at dots
  have bone : b.readVReg64 9 = 0x3ff0000000000000 := by
    rw [blive _ (by decide) (by decide) (by decide) (by decide),alive _ (by decide) (by decide),h.one]
  have scale := standard_scalar_scale b bone
  dsimp only at scale
  change t.readVReg32 28 = _ ∧ evalFpCvt64To32 (t.readVReg64 29) = _ ∧ t.readVReg32 27 = _ at scale
  rw [dots.1,dots.2.1,dots.2.2.1,dots.2.2.2] at scale
  have td : t.readVReg64 26 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val)) := by
    rw [tlive _ (by decide) (by decide) (by decide) (by decide),blive _ (by decide) (by decide) (by decide) (by decide),ad]
  have tm : t.readVReg64 25 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val)) := by
    rw [tlive _ (by decide) (by decide) (by decide) (by decide),blive _ (by decide) (by decide) (by decide) (by decide),alive _ (by decide) (by decide),h.minimum]
  have tr : t.regs = s.regs := T.2.1.trans (B.2.1.trans A.2.2.2.1)
  have ur : u.regs = s.regs := U.2.2.2.2.1.trans tr
  have um : u.mem = s.mem := U.2.2.2.2.2.1.trans (T.1.trans (B.1.trans A.2.2.1))
  have ucmp := scalar_compare_grid t d m td tm (by rw [tr,h.epsilon])
  have out0 : u.mem.canWrite (scalarOutBase u) 4 = true := by unfold scalarOutBase; rw [um,ur]; exact h.outX
  have out1 : u.mem.canWrite (u.regs.read 11) 4 = true := by rw [um,ur]; exact h.outY
  have out2 : u.mem.canWrite (u.regs.read 11+4#64) 4 = true := by rw [um,ur]; exact h.outZ
  have F := standard_scalar_store_effect u out0 out1 out2
  have ub : scalarOutBase u = scalarOutBase s := by unfold scalarOutBase; rw [ur]
  have zbig : (u.regs.read 17).truncate 32 = 0x461c4000 := by rw [ur,h.bigZ]
  have fdef : execWords standardScalarBlock s = f := by
    rw [scalar_block_measured,exec_append,exec_append,exec_append,exec_append]
  rw [fdef]
  refine ⟨?_, F.2.1.trans ur, F.2.2.1.trans (U.2.2.2.2.2.2.1.trans (T.2.2.1.trans (B.2.2.1.trans A.2.2.2.2.1))),?_,?_⟩
  · intro c hc
    have read := standard_scalar_readback u c hc
    rw [ub] at read
    rw [F.1,read]
    unfold selectedDepth standardPixel
    dsimp only
    rw [U.1,U.2.1,U.2.2.1,ucmp,zbig,scale.1,scale.2.1,scale.2.2]
    rw [grid_minimum_guard d m]
  · have hp0 : a.pc = s.pc+12#64 := scalar_input_pc s h.inputReadable
    have hp1 : b.pc = a.pc+64#64 := dot_pc a
    have hp2 : t.pc = b.pc+48#64 := scale_pc b
    have hp3 : u.pc = t.pc+16#64 := U.2.2.2.2.2.2.2
    change f.pc = _
    rw [F.2.2.2,hp3,hp2,hp1,hp0]
    bv_omega
  · intro p hp
    rw [F.1]
    have H := standard_scalar_other u p (by rw [ub]; exact hp)
    rw [um] at H
    exact H

/-- Reference scalar block preserves all canonical Q inputs and memory permissions. -/
theorem standard_scalar_block_live (s : Arm64.State) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : StandardScalarHead s width height x y d m) :
    let f := execWords standardScalarBlock s
    (∀ r : BitVec 5, r≠26 → r≠27 → r≠28 → r≠29 → r≠30 → f.readVReg64 r=s.readVReg64 r) ∧
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem f.mem := by
  let a := execWords scalarInputWords s
  let b := execWords dotWords a
  let t := execWords scaleWords b
  let u := execWords minimumCompareWords t
  have A := scalar_input s h.inputReadable
  have B := dot_frame a
  have T := scale_frame b
  have U := scalar_compare t
  have ur : u.regs=s.regs := U.2.2.2.2.1.trans (T.2.1.trans (B.2.1.trans A.2.2.2.1))
  have um : u.mem=s.mem := U.2.2.2.2.2.1.trans (T.1.trans (B.1.trans A.2.2.1))
  have out0 : u.mem.canWrite (scalarOutBase u) 4=true := by unfold scalarOutBase; rw [um,ur]; exact h.outX
  have out1 : u.mem.canWrite (u.regs.read 11) 4=true := by rw [um,ur]; exact h.outY
  have out2 : u.mem.canWrite (u.regs.read 11+4#64) 4=true := by rw [um,ur]; exact h.outZ
  have F := standard_scalar_store_effect u out0 out1 out2
  dsimp only
  rw [scalar_block_measured,exec_append,exec_append,exec_append,exec_append]
  change (∀ r : BitVec 5, r≠26 → r≠27 → r≠28 → r≠29 → r≠30 →
    (execWords standardScalarStoreWords u).readVReg64 r=s.readVReg64 r) ∧ _
  constructor
  · intro r h26 h27 h28 h29 h30
    exact (standard_scalar_store_live u out0 out1 out2 r h26).trans
      ((scalar_compare_live t r h26 h29 h30).trans
        ((preserve64 b t r (T.2.2.2 r h27 h28 h29 h30)).trans
          ((preserve64 a b r (B.2.2.2 r h27 h28 h29 h30)).trans
            (preserve64 s a r (A.2.2.2.2.2 r h26 h27)))))
  · change NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords standardScalarStoreWords u).mem
    rw [F.1,← um]
    exact standard_stored_mono u

end StereoApprox.Canonical
