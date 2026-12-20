import Std.Tactic.BVDecide

/-! The byte-lane recurrence used by the compiled path8 NEON kernel.
This proves the lane arithmetic against a widened quantized recurrence;
a machine-code loop theorem would additionally prove loads, stores, minimum
reduction, padding and induction through the input rows. -/
namespace StereoApprox

def min8 (a b : BitVec 8) := if a < b then a else b
def min16 (a b : BitVec 16) := if a < b then a else b

def satAdd8 (a b : BitVec 8) : BitVec 8 :=
  let sum := a.zeroExtend 9+b.zeroExtend 9
  if sum > 255 then 255 else sum.truncate 8

def path8 (c a b n m : BitVec 8) : BitVec 8 :=
  c + (min8 (min8 (min8 a (satAdd8 m 100)) (satAdd8 b 25)) (satAdd8 n 25) - m)

def pathWide (c a b n m : BitVec 8) : BitVec 16 :=
  c.zeroExtend 16 + (min16 (min16 (min16 (a.zeroExtend 16)
    (m.zeroExtend 16+100)) (b.zeroExtend 16+25)) (n.zeroExtend 16+25) - m.zeroExtend 16)

theorem path8_lane (c a b n m : BitVec 8)
    (hc : c ≤ 127) (ha : a ≤ 227) (hm : m ≤ a)
    (hb : m ≤ b) (hn : m ≤ n) :
    (path8 c a b n m).zeroExtend 16 = pathWide c a b n m ∧
      path8 c a b n m ≤ 227 := by
  unfold path8 pathWide satAdd8 min8 min16
  bv_decide

end StereoApprox
