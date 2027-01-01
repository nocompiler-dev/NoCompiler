import PopBinary
namespace London.Pop
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {s : State} {m : Memory} {A : Quad.Mem} {i : Nat}
  {a j c d e z p q r t u : W} {f : PState}

theorem four (k : Nat) : w k <<< 2 = w (4*k) := by
  apply BitVec.eq_of_toNat_eq
  simp [w,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem first (k : Nat) (lo : 1 ≤ k) : w (4*k) - 2 = w (4*k-2) := by
  have e : w (4*k-2) + 2 = w (4*k) := by
    conv => rhs; rw [show 4*k = 4*k-2+2 by omega]
    simp [w,BitVec.ofNat_add]
  rw [← e]; generalize w (4*k-2) = x; bv_omega

theorem offset8 (s : State) (i : Nat) : addr s (w i) + 8 = addr s (w (i+1)) := by
  rw [show w (i+1) = w i + 1 by simp [w,BitVec.ofNat_add]]
  unfold addr
  generalize base s = b
  generalize w i = x
  bv_omega

theorem offset16 (s : State) (i : Nat) (lo : 1 ≤ i) :
    addr s (w (4*i-2)) + 16 = addr s (w (4*i)) := by
  rw [show (16 : W) = 8+8 by decide, ← BitVec.add_assoc, offset8, offset8]
  rw [show 4*i-2+1+1 = 4*i by omega]

theorem Safe.pair (h : Safe s m A) (hi : i ≤ size s) :
    let x := atKey s m i
    let y := atKey s m (i+1)
    let k := Quad.pick A i (i+1)
    (if ConditionHolds .CS (cmp y x) then w i else w i + 1) = w k ∧
    (if ConditionHolds .CC (cmp y x) then y else x) = atKey s m k := by
  have e : atKey s m (i+1) < atKey s m i ↔ A (i+1) < A i := by
    rw [BitVec.lt_def,h.read _ (by omega),h.read _ (by omega)]
  simp only [carry,cc,decide_eq_true_eq,e,Quad.pick]
  split <;> simp_all [w,BitVec.ofNat_add]

theorem Safe.merge (h : Safe s m A) {l : Nat} (hi : i ≤ size s+1) (hl : l ≤ size s+1) :
    let x := atKey s m i
    let y := atKey s m l
    let k := Quad.pick A i l
    (if ConditionHolds .CC (cmp y x) then w l else w i) = w k ∧
    (if ConditionHolds .CC (cmp y x) then y else x) = atKey s m k := by
  have e : atKey s m l < atKey s m i ↔ A l < A i := by
    rw [BitVec.lt_def,h.read _ hl,h.read _ hi]
  simp only [cc,decide_eq_true_eq,e,Quad.pick]
  split <;> simp_all

theorem quad_choose (h : Safe s m A) (lo : 1 ≤ i) (hi : i ≤ size s)
    (more : 4*i-2 ≤ size s)
    (cont : ∀ (g : PState) (x y b l : W),
      let k := Quad.select4 A (size s) i
      Path s opt Quad.quad A i
        (S s 0x2258dc g m (w i) (w k) x d e (addr s (w (4*i-2))) (atKey s m k) y b l u)) :
    Path s opt Quad.quad A i
      (S s 0x2258a4 f m (w i) (w (4*i-2)) (w (4*i)) d e z p q r t u) := by
  apply back Q8a4
  have zero : ∀ x : W, x+0 = x := by intro x; simp
  apply back (Q8a8 (by rw [zero]; exact h.rd _ (by omega))
    (by rw [zero,offset8]; exact h.rd _ (by omega)))
  rw [zero,offset8]
  apply back (Q8ac.trans Q8b0)
  have pair := h.pair more
  by_cases full : 4*i ≤ size s
  · simp only [higher,h.le (show 4*i ≤ 4*size s+4 by omega),full,not_true,↓reduceIte]
    apply back (Q8b4 (by rw [offset16 s i lo]; exact h.rd _ (by omega))
      (by rw [offset16 s i lo,offset8]; exact h.rd _ (by omega)))
    rw [offset16 s i lo,offset8]
    apply back (Q8b8.trans (Q8bc.trans Q8c0))
    simp only [atKey,key] at pair
    erw [pair.1,pair.2]
    apply back (Q8c4.trans (Q8c8.trans Q8cc))
    have pair2 := h.pair full
    simp only [atKey,key] at pair2
    erw [pair2.1,pair2.2]
    apply back (Q8d0.trans (Q8d4.trans Q8d8))
    have merge := h.merge (i := Quad.pick A (4*i-2) (4*i-2+1)) (l := Quad.pick A (4*i) (4*i+1))
      (by unfold Quad.pick; split <;> omega) (by unfold Quad.pick; split <;> omega)
    simp only [atKey,key] at merge
    erw [merge.1,merge.2]
    simp only [Quad.select4,show ¬4*i > size s by omega,↓reduceIte] at cont
    exact cont _ _ _ _ _
  · simp only [higher,h.le (show 4*i ≤ 4*size s+4 by omega),full,not_false_eq_true,↓reduceIte]
    apply back (Qa64.trans (Qa68.trans (Qa6c.trans Qa70)))
    simp only [atKey,key] at pair
    erw [pair.1,pair.2]
    simp only [Quad.select4,show 4*i > size s by omega,↓reduceIte] at cont
    exact cont _ _ _ _ _

theorem quad_loop {m : Memory} {A : Quad.Mem} {i : Nat} {f : PState} {j c z p q r t : W}
    (h : Safe s m A) (lo : 1 ≤ i) (hi : i ≤ size s+1) :
    Path s opt Quad.quad A i (S s 0x225894 f m (w i) j c d e z p q r t u) := by
  apply back (Q894.trans (Q898.trans (Q89c.trans Q8a0)))
  rw [four,first i lo]
  have le := h.le (show 4*i-2 ≤ 4*size s+4 by omega)
  by_cases more : 4*i-2 ≤ size s
  · simp only [higher,le,more,not_true,↓reduceIte]
    apply quad_choose h lo (by omega) more
    intro g x y b l
    let k := Quad.select4 A (size s) i
    have spec := Quad.select4_spec A (size s) i lo more
    have can : Quad.Child Quad.quad (size s) i k ∨ k = size s + 1 := spec.1
    have hk : k ≤ size s+1 := can.elim (fun c => Nat.le.step c.2.1) Nat.le_of_eq
    change Path _ _ _ _ _ (S s _ _ _ _ (w k) _ _ _ _ (key s m (w k)) _ _ _ _)
    apply back (Q8dc.trans Q8e0)
    by_cases stop : (tail s).toNat ≤ A k
    · simp only [ls,h.cmpKey hk,stop,decide_true,↓reduceIte]
      exact finishQ h lo hi (fun l cl => Nat.le_trans stop (spec.2.1 l cl))
    simp only [ls,h.cmpKey hk,stop,decide_false,Bool.false_eq_true,↓reduceIte]
    have child := can.resolve_right (by intro atEnd; rw [atEnd,h.last] at stop; exact stop (Nat.le_refl _))
    have up : i < k := child.2.2 ▸ (Quad.quad.valid k child.1).2
    have below := child.2.1
    apply back ((Q8e4 (h.wr i lo hi)).trans (Q8e8.trans Q8ec))
    apply promote child (Nat.lt_of_not_ge stop) spec.2.1
    exact quad_loop (h.promoted lo (by omega) hk) (by omega) (by omega)
  · simp only [higher,le,more,not_false_eq_true,↓reduceIte]
    apply finishQ h lo hi
    intro l cl
    rw [Quad.child4 lo] at cl
    omega
termination_by size s - i
decreasing_by omega
#print axioms quad_loop
end London.Pop
