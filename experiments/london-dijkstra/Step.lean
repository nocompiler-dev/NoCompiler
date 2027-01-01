import Std

-- One sift-down decision. index selects destination or key written to parent.
-- The old last slot still holds tail when the right child is missing.
abbrev W := BitVec 64

def step (p c n l r t : W) (guard index : Bool) : W :=
  let right := (!guard || decide (c < n)) && decide (r < l)
  let k := if right then r else l
  if t ≤ k then (if index then p else t) else
    if index then (if right then c+1 else c) else k

theorem sentinel (index : Bool) (p c n l r t : W) (hc : c ≤ n) (hr : c = n → r = t) :
    step p c n l r t true index = step p c n l r t false index := by
  unfold step
  bv_decide

theorem bounds (j n len : W) (hj : 0 < j) (hn : n < 0x1000000000000000)
    (h : j ≤ n) (hc : j <<< 1 ≤ n) (hlen : n+1 < len) :
    j < len ∧ (j <<< 1) + 1 < len ∧ ((j <<< 1) ||| 1) = (j <<< 1) + 1 ∧
    j < (j <<< 1) := by
  bv_decide
