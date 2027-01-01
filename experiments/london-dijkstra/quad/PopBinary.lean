import PopMemory
namespace London.Pop
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {s : State} {m : Memory} {A : Quad.Mem} {i : Nat}
  {a j c d e z p q r t u : W} {f : PState}

theorem twice (k : Nat) : w k <<< 1 = w (2*k) := by
  apply BitVec.eq_of_toNat_eq
  simp [w,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem odd (k : Nat) : (w (2*k) ||| 1) = w (2*k+1) := by
  rw [show w (2*k+1) = w (2*k) + 1 by simp [w,BitVec.ofNat_add],← twice]
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  ext i hi
  by_cases h : i = 0
  · subst i; simp
  · simp [BitVec.getElem_one, h]

theorem Safe.fit (h : Safe s m A) {k : Nat} (hk : k ≤ size s) : w k < len s := by
  have := h.cap
  simp [w, BitVec.lt_def]; omega

theorem Safe.less (h : Safe s m A) {k : Nat} (hk : k ≤ 4*size s+4) :
    (w k < n s) ↔ k < size s := by
  have := h.small
  change ((w k).toNat < size s) ↔ _
  rw [show (w k).toNat = k from Nat.mod_eq_of_lt (by omega)]

theorem Safe.le (h : Safe s m A) {k : Nat} (hk : k ≤ 4*size s+4) :
    (w k ≤ n s) ↔ k ≤ size s := by
  have := h.small
  change ((w k).toNat ≤ size s) ↔ _
  rw [show (w k).toNat = k from Nat.mod_eq_of_lt (by omega)]

theorem Safe.cmpKey (h : Safe s m A) {k : Nat} (hk : k ≤ size s+1) :
    (tail s ≤ key s m (w k)) ↔ (tail s).toNat ≤ A k := by
  change _ ≤ (atKey s m k).toNat ↔ _
  rw [h.read k hk]

theorem Safe.promoted (h : Safe s m A) {k : Nat} (lo : 1 ≤ i) (hi : i ≤ size s)
    (hk : k ≤ size s+1) :
    Safe s (m.write64 (addr s (w i)) (key s m (w k))) (Quad.put A i (A k)) := by
  have step := h.store lo (by omega) (atKey s m k) (by intro; omega)
  rw [h.read k hk] at step
  exact step

-- The child selector dispatches to the same continuation for both branches.
theorem binary_choose (h : Safe s m A) (_lo : 1 ≤ i) (more : 2*i ≤ size s)
    (cont : ∀ (g : PState) (x y : W),
      Path s orig Quad.binary A i
        (S s 0x2258c8 g m (w (Quad.select2 A (size s) i)) (w i) (w (2*i)) x y z p q r t u)) :
    Path s orig Quad.binary A i (S s 0x2258a8 f m a (w i) (w (2*i)) d e z p q r t u) := by
  apply back (L0.trans L1)
  by_cases two : 2*i < size s
  · simp only [carry,h.less (show 2*i ≤ 4*size s+4 by omega),two,not_true,↓reduceIte]
    apply back L2
    rw [odd]
    apply back (L3 (h.rd _ (by omega)))
    apply back (L4 (h.rd _ (by omega)))
    apply back (L5.trans L6)
    have test : (key s m (w (2*i+1)) < key s m (w (2*i))) ↔ A (2*i+1) < A (2*i) := by
      change (atKey s m (2*i+1)).toNat < (atKey s m (2*i)).toNat ↔ _
      rw [h.read _ (by omega),h.read _ (by omega)]
    simp only [Quad.select2,two,↓reduceIte,Quad.pick] at cont
    by_cases right : A (2*i+1) < A (2*i)
    · simp only [cc,test,right,decide_true,↓reduceIte] at *
      exact cont _ _ _
    · simp only [cc,test,right,decide_false,Bool.false_eq_true,↓reduceIte] at *
      exact back L7 (cont _ _ _)
  · simp only [carry,h.less (show 2*i ≤ 4*size s+4 by omega),two,not_false_eq_true,↓reduceIte]
    simp only [Quad.select2,two,↓reduceIte] at cont
    exact back L7 (cont _ _ _)

theorem binary_loop {m : Memory} {A : Quad.Mem} {i : Nat} {f : PState} {a d e : W} (h : Safe s m A) (lo : 1 ≤ i) (more : 2*i ≤ size s) :
    Path s orig Quad.binary A i (S s 0x2258a8 f m a (w i) (w (2*i)) d e z p q r t u) := by
  apply binary_choose h lo more
  intro g x y
  let k := Quad.select2 A (size s) i
  obtain ⟨child,best⟩ := Quad.select2_spec A (size s) i lo more
  have hk : k ≤ size s := child.2.1
  have up : i < k := child.2.2 ▸ (Quad.binary.valid k child.1).2
  change Path _ _ _ _ _ (S s _ _ _ (w k) _ _ _ _ _ _ _ _ _ _)
  apply back (L8.trans L9)
  simp only [carry,h.fit hk,not_true,↓reduceIte]
  apply back (L10 (h.rd _ (by omega)))
  apply back (L11.trans L12)
  have test := h.cmpKey (show k ≤ size s+1 by omega)
  by_cases stop : (tail s).toNat ≤ A k
  · simp only [ls,test,stop,decide_true,↓reduceIte]
    apply back L21
    exact finishB h lo (by omega) (fun l cl => Nat.le_trans stop (best l cl))
  simp only [ls,test,stop,decide_false,Bool.false_eq_true,↓reduceIte]
  apply back (L13.trans L14)
  simp only [carry,h.fit (show i ≤ size s by omega),not_true,↓reduceIte]
  apply back (L15.trans (L16 (h.wr i lo (by omega))))
  apply back (L17.trans (L18.trans L19))
  apply promote child (Nat.lt_of_not_ge stop) best
  have next := h.promoted lo (by omega) (show k ≤ size s+1 by omega)
  rw [twice]
  by_cases again : 2*k ≤ size s
  · simp only [ls,h.le (show 2*k ≤ 4*size s+4 by omega),again,decide_true,↓reduceIte]
    exact binary_loop next (by omega) again
  · simp only [ls,h.le (show 2*k ≤ 4*size s+4 by omega),again,decide_false,Bool.false_eq_true,↓reduceIte]
    apply back L20
    apply finishB next (by omega) (by omega)
    intro l cl
    change Quad.Child Quad.binary (size s) k l at cl
    simp only [Quad.Child,Quad.binary] at cl
    omega
termination_by size s - i
decreasing_by omega

#print axioms binary_loop
end London.Pop
