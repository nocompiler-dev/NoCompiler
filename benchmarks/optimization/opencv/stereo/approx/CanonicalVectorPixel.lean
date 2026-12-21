import CanonicalVectorDots
import CanonicalVectorFinal
import CanonicalPixel

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Canonical Q and per-lane input relation immediately after the measured
vector load and unsigned column conversion. -/
structure VectorLaneQ (s : Arm64.State) (i : Nat) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) : Prop where
  y : lane64 (s.readVReg128 31) i = index64 y.val
  q00 : lane64 (s.readVReg128 1) 0 = 0x3ff0000000000000
  q01 : lane64 (s.readVReg128 2) 0 = 0
  q02 : lane64 (s.readVReg128 3) 0 = 0
  q03 : lane64 (s.readVReg128 30) i = center64 width.val
  q10 : lane64 (s.readVReg128 5) 0 = 0
  q11 : lane64 (s.readVReg128 6) 0 = 0x3ff0000000000000
  q12 : lane64 (s.readVReg128 7) 0 = 0
  q13 : lane64 (s.readVReg128 29) i = center64 height.val
  q20 : lane64 (s.readVReg128 17) 0 = 0
  q21 : lane64 (s.readVReg128 18) 0 = 0
  q22 : lane64 (s.readVReg128 19) 0 = 0
  q23 : lane64 (s.mem.read128 (s.sp+176#64)) i = 0x408f400000000000
  q30 : lane64 (s.readVReg128 21) 0 = 0
  q31 : lane64 (s.readVReg128 22) 0 = 0
  q32 : lane64 (s.readVReg128 23) 0 = 0x4024000000000000
  q33 : lane64 (s.mem.read128 (s.sp+160#64)) i = 0
  min : lane64 (s.mem.read128 (s.sp+144#64)) i = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
  epsilon : s.regs.read 16 = epsilon64
  bigZ : (s.regs.read 17).truncate 32 = 0x461c4000

structure VectorLaneCut (s : Arm64.State) (i : Nat) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) : Prop extends VectorLaneQ s i width height y m where
  x : lane64 (s.readVReg128 13) i = index64 x.val
  d : lane32 (s.readVReg128 14) i = disparity32 (BitVec.ofNat 16 d.val)

private theorem one_lane (i : Nat) (hi : i<2) : lane64 0x3ff00000000000003ff0000000000000 i = 0x3ff0000000000000 := by
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl|rfl <;> decide

/-- Each vector homogeneous dot is the scalar canonical expression, with
its actual differing FMLA operand order justified on finite inputs. -/
theorem vector_dot_pixel (s : Arm64.State) (i : Nat) (hi : i<2) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : VectorLaneCut s i width height x y d m) :
    let X := index64 x.val
    let Y := index64 y.val
    let D := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
    lane64 (vectorXDot s) i = dot X Y D 0x3ff0000000000000 0 0 (center64 width.val) 0 ∧
    lane64 (vectorYDot s) i = dot X Y D 0 0x3ff0000000000000 0 (center64 height.val) 0 ∧
    lane64 (vectorZDot s) i = dot X Y D 0 0 0 0x408f400000000000 0 ∧
    lane64 (vectorWDot s) i = dot X Y D 0 0 0x4024000000000000 0 0 := by
  dsimp only
  have X := index_facts x
  have Y := index_facts y
  have D := disparity_grid d
  have fx : Finite64 (index64 x.val) := ⟨x.val,X.1⟩
  have fy : Finite64 (index64 y.val) := ⟨y.val,Y.1⟩
  have fd : Finite64 (evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))) := ⟨_,D⟩
  have hd : lane64 (widen (s.readVReg128 14)) i = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val)) := by
    unfold widen; rw [widen_lane _ _ i hi]; simpa using congrArg evalFpCvt32To64 h.d
  unfold vectorXDot vectorYDot vectorZDot vectorWDot
  rw [vector_dot_lane _ _ _ _ _ _ _ i hi,vector_dot_lane _ _ _ _ _ _ _ i hi,vector_dot_lane _ _ _ _ _ _ _ i hi,
    vector_dot_lane _ _ _ _ _ _ _ i hi,h.x,h.y,hd,h.q00,h.q01,h.q02,h.q03,h.q10,h.q11,h.q12,h.q13,
    h.q20,h.q21,h.q22,h.q23,h.q30,h.q31,h.q32,h.q33]
  rw [vector_dot_x _ _ _ _ fx fy fd X.2.1 X.2.2, dot_x _ _ _ _ fx fy fd X.2.1 X.2.2,
    vector_dot_y _ _ _ _ fx fy fd Y.2.1 Y.2.2,dot_y _ _ _ _ fx fy fd Y.2.1 Y.2.2,
    vector_dot_z _ _ _ fx fy fd,dot_z _ _ _ fx fy fd,vector_dot_w _ _ _ fx fy fd,dot_w _ _ _ fx fy]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The two actual arithmetic slices implement each standard canonical pixel
including the minimum mask and sentinel. Input is a decoded vector cut. -/
theorem vector_cut_pixel (s : Arm64.State) (i : Nat) (hi : i<2) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : VectorLaneCut s i width height x y d m)
    (ha : s.spAligned = true)
    (h0 : s.mem.canRead (s.sp+160#64) 16 = true) (h1 : s.mem.canRead (s.sp+176#64) 16 = true)
    (hm : s.mem.canRead (s.sp+144#64) 16 = true) :
    let t := execWords (vectorDotsWords ++ vectorFinalWords) s
    let p := standardPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
    lane32 (t.readVReg128 26) i = p.1 ∧ lane32 (t.readVReg128 27) i = p.2.1 ∧ lane32 (t.readVReg128 28) i = p.2.2 := by
  let a := execWords vectorDotsWords s
  let t := execWords vectorFinalWords a
  have A := vector_dots s ha h0 h1
  have ah : a.spAligned = true := by unfold State.spAligned at *; rw [A.2.2.2.2.2.2.2.1]; exact ha
  have hm' : a.mem.canRead (a.sp+144#64) 16 = true := by rw [A.2.2.2.2.2.2.1,A.2.2.2.2.2.2.2.1]; exact hm
  have F := vector_final a ah hm'
  have D := vector_dot_pixel s i hi width height x y d m h
  dsimp only at D
  dsimp only
  rw [exec_append,F.1,F.2.1,F.2.2.1]
  unfold vectorOutputX vectorOutputY vectorOutputZ vectorKeepMask
  rw [A.1,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1,A.2.2.2.2.2.2.1,A.2.2.2.2.2.2.2.1,h.epsilon]
  -- The mask is zero exactly for nonminimum lanes.
  have mask : lane64 (compareGE (broadcast64 epsilon64)
       (fabsDiff (widen (s.readVReg128 14)) (s.mem.read128 (s.sp+144#64)))) i = if d ≠ m then 0#64 else ~~~0#64 := by
    rw [compare_ge_lane _ _ i hi,broadcast64_lane _ i hi,fabs_diff_lane _ _ i hi]
    have hd : lane64 (widen (s.readVReg128 14)) i = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val)) := by
      unfold widen; rw [widen_lane _ _ i hi]; simpa using congrArg evalFpCvt32To64 h.d
    rw [hd,h.min]
    exact grid_compare_mask d m
  rw [mask_select_lane _ _ _ i hi (decide (d≠m)) (by simpa using mask),broadcast32_lane _ i hi,h.bigZ]
  unfold narrow multiply widen divide
  simp only [narrow_lane _ i hi,mul64_lane _ _ i hi,widen_lane _ _ i hi,div64_lane _ _ i hi,one_lane i hi,
    Bool.false_eq_true,ite_false,Nat.zero_add,D.1,D.2.1,D.2.2.1,D.2.2.2]
  unfold standardPixel standardCoordinate
  dsimp only
  rw [grid_minimum_guard d m]
  exact ⟨rfl,rfl,rfl⟩

end StereoApprox.Canonical
