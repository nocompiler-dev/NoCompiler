import Std.Tactic.BVDecide

/-! Exact normalized byte-state transition under an observed path-span guard.
This is a candidate for a hybrid lossless representation, not a deployed path.
An exact 16-bit state is needed when its span exceeds 255. -/
namespace Stereo.LosslessNarrow

def min8 (a b : BitVec 8) := if a < b then a else b
def min16 (a b : BitVec 16) := if a < b then a else b

def satAdd200 (a : BitVec 8) : BitVec 8 :=
  let sum := a.zeroExtend 9+200
  if sum > 255 then 255 else sum.truncate 8

/-- Given an exact previous path normalized by its minimum, whose lanes all
fit in bytes, saturating the P1 addition cannot change the selected transition:
the unshifted current disparity is <=255. P2=800 cannot win against it.
Missing neighbors can use 255, since their saturated addition cannot win either. -/
theorem transition (a b n : BitVec 8) :
    (min8 a (satAdd200 (min8 b n))).zeroExtend 16 =
      min16 (min16 (min16 (a.zeroExtend 16) (b.zeroExtend 16+200))
                   (n.zeroExtend 16+200)) 800 := by
  unfold min8 min16 satAdd200
  bv_decide

/-- Exact current-state storage is eligible when the full path span is <=255. -/
theorem eligible {lane m M : Int} (hm : m ≤ lane) (hM : lane ≤ M)
    (span : M-m ≤ 255) : 0 ≤ lane-m ∧ lane-m ≤ 255 := by omega

/-- Restore all three path minima before the original absolute-cost uniqueness
and collision tests; retaining the offset is necessary even for exact deltas. -/
theorem restore_sum (l t r ml mt mr : Int) :
    (l-ml)+(t-mt)+(r-mr)+ml+mt+mr = l+t+r := by omega

end Stereo.LosslessNarrow
#print axioms Stereo.LosslessNarrow.transition
#print axioms Stereo.LosslessNarrow.eligible
#print axioms Stereo.LosslessNarrow.restore_sum
