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
