import CanonicalPixel

namespace StereoApprox.Canonical
open Arm64 NoCompiler.FP

/-- A nonempty-frame minimum is characterized by membership and lower bound.
This captures the common output expected of the two OpenCV min/max calls. -/
def IsMinimum (frame : List (Fin 65536)) (m : Fin 65536) : Prop :=
  m ∈ frame ∧ ∀ d ∈ frame, (BitVec.ofNat 16 m.val).toInt ≤ (BitVec.ofNat 16 d.val).toInt

def disparityValue (d : Fin 65536) : Rat := (BitVec.ofNat 16 d.val).toInt / (16 : Rat)

theorem converted_minimum (frame : List (Fin 65536)) (m : Fin 65536) (hm : IsMinimum frame m) :
    disparityValue m ∈ frame.map disparityValue ∧
      ∀ v ∈ frame.map disparityValue, disparityValue m ≤ v := by
  constructor
  · exact List.mem_map_of_mem hm.1
  · intro v hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    have H := hm.2 d hd
    have Hr := Rat.intCast_le_intCast.mpr H
    unfold disparityValue
    grind

/-- The actual binary32 conversion preserves the signed-short order. -/
theorem disparity32_value (d : Fin 65536) :
    fpVal fpFormat32 (disparity32 (BitVec.ofNat 16 d.val)) = some (disparityValue d) := by
  revert d
  native_decide

theorem disparity32_order (a b : Fin 65536) :
    fpLt fpFormat32 (disparity32 (BitVec.ofNat 16 a.val))
      (disparity32 (BitVec.ofNat 16 b.val)) =
      decide ((BitVec.ofNat 16 a.val).toInt < (BitVec.ofNat 16 b.val).toInt) := by
  rw [fpLt_val _ _ _ (disparity32_value a) (disparity32_value b)]
  apply decide_eq_decide.mpr
  unfold disparityValue
  constructor
  · intro h
    apply Rat.intCast_lt_intCast.mp
    grind
  · intro h
    have H := Rat.intCast_lt_intCast.mpr h
    grind

/-- A strict-comparison reduction chooses the same source index before and
    after exact conversion, including ties. -/
theorem converted_minimum_fold (frame : List (Fin 65536)) (seed : Fin 65536) :
    frame.foldl (fun m d => if fpLt fpFormat32
      (disparity32 (BitVec.ofNat 16 d.val))
      (disparity32 (BitVec.ofNat 16 m.val)) then d else m) seed =
    frame.foldl (fun m d => if (BitVec.ofNat 16 d.val).toInt <
      (BitVec.ofNat 16 m.val).toInt then d else m) seed := by
  induction frame generalizing seed with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.foldl_cons]
    simp only [disparity32_order d seed, decide_eq_true_eq]
    exact ih _

/-- Finite row and frame composition of the source-level exact pixel theorem.
The same minimum and dimensions are supplied to both paths. This is an
output-array theorem independent of the machine memory traversal. -/
theorem frame_exact (width height : Fin 2593) (m : Fin 65536)
    (source : Fin 2592 → Fin 2592 → Fin 65536) :
    ∀ (x y : Fin 2592), x.val < width.val → y.val < height.val →
      standardPixel width.val height.val x.val y.val (BitVec.ofNat 16 (source x y).val) (BitVec.ofNat 16 m.val) =
      fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 (source x y).val) (BitVec.ofNat 16 m.val) := by
  intro x y hx hy
  exact pixel_exact width height x y (source x y) m hx hy

end StereoApprox.Canonical
