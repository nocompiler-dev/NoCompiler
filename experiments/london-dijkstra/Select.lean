import Heap
namespace London.Quad

def pick (a : Mem) (i j : Nat) := if a j < a i then j else i

-- The two LDPs and three comparisons, including the short path.
def select4 (a : Mem) (n i : Nat) :=
  let l := 4*i-2
  let p := pick a l (l+1)
  if 4*i > n then p else pick a p (pick a (4*i) (4*i+1))

theorem pick_spec (a : Mem) (l r : Nat) :
    (pick a l r = l ∨ pick a l r = r) ∧
    a (pick a l r) ≤ a l ∧ a (pick a l r) ≤ a r := by
  unfold pick
  split <;> simp_all <;> omega

theorem child4 {n i k : Nat} (hi : 1 ≤ i) :
    Child quad n i k ↔ 4*i-2 ≤ k ∧ k ≤ 4*i+1 ∧ k ≤ n := by
  simp [Child,quad]; omega

theorem select4_spec (a : Mem) (n i : Nat) (hi : 1 ≤ i) (more : 4*i-2 ≤ n) :
    (Child quad n i (select4 a n i) ∨ select4 a n i = n+1) ∧
    (∀ k, Child quad n i k → a (select4 a n i) ≤ a k) ∧
    4*i-1 ≤ n+1 ∧ (4*i ≤ n → 4*i+1 ≤ n+1) := by
  have p := pick_spec a (4*i-2) (4*i-2+1)
  have q := pick_spec a (4*i) (4*i+1)
  have r := pick_spec a (pick a (4*i-2) (4*i-2+1)) (pick a (4*i) (4*i+1))
  simp only [select4, child4 hi]
  split
  · refine ⟨by omega, ?_, by omega, by omega⟩
    intro k h
    have cases : k = 4*i-2 ∨ k = 4*i-2+1 := by omega
    rcases cases with e | e <;> rw [e] <;> omega
  · refine ⟨by omega, ?_, by omega, by omega⟩
    intro k h
    have cases : k = 4*i-2 ∨ k = 4*i-2+1 ∨ k = 4*i ∨ k = 4*i+1 := by omega
    rcases cases with e | e | e | e <;> rw [e] <;> omega

-- Raw operational model. The tail slot is not cleared after shrinking.
def sift4 (a : Mem) (n i v : Nat) : Mem :=
  if _h : 1 ≤ i ∧ 4*i-2 ≤ n then
    let j := select4 a n i
    if v ≤ a j then put a i v
    else sift4 (put a i (a j)) n j v
  else put a i v
termination_by n+1-i
decreasing_by
  have s := (select4_spec a n i _h.1 _h.2).1
  rw [child4 _h.1] at s
  omega

theorem sift4_sound (a : Mem) (n i v : Nat) (hi : 1 ≤ i) (tail : a (n+1) = v) :
    Down quad n v i a (sift4 a n i v) := by
  rw [sift4]
  split
  next h =>
    have s := select4_spec a n i hi h.2
    dsimp only
    split
    next done => exact .stop (fun k c => Nat.le_trans done (s.2.1 k c))
    next move =>
      have c : Child quad n i (select4 a n i) := s.1.resolve_right (by
        intro e; rw [e,tail] at move; exact move (Nat.le_refl _))
      refine .step c (Nat.lt_of_not_ge move) s.2.1 ?_
      apply sift4_sound _ n _ v (by have := c.1; omega)
      simp [put,show n+1 ≠ i by omega,tail]
  next h =>
    apply Down.stop
    intro k c
    rw [child4 hi] at c
    omega
termination_by n+1-i
decreasing_by
  have p := c
  rw [child4 hi] at p
  omega

theorem quad_pop (a : Mem) (n : Nat) :
    Pop quad n a (sift4 a n 1 (a (n+1))) :=
  sift4_sound a n 1 _ (by omega) rfl

#print axioms quad_pop
end London.Quad

namespace London.Quad

def select2 (a : Mem) (n i : Nat) :=
  if 2*i < n then pick a (2*i) (2*i+1) else 2*i

theorem select2_spec (a : Mem) (n i : Nat) (hi : 1 ≤ i) (more : 2*i ≤ n) :
    Child binary n i (select2 a n i) ∧
    (∀ k, Child binary n i k → a (select2 a n i) ≤ a k) := by
  have p := pick_spec a (2*i) (2*i+1)
  simp only [select2,Child,binary]
  split
  · refine ⟨by omega, ?_⟩
    intro k c
    have : k = 2*i ∨ k = 2*i+1 := by omega
    rcases this with e | e <;> rw [e] <;> omega
  · refine ⟨by omega, ?_⟩
    intro k c
    rw [show k = 2*i by omega]
    exact Nat.le_refl _

def sift2 (a : Mem) (n i v : Nat) : Mem :=
  if _h : 1 ≤ i ∧ 2*i ≤ n then
    let j := select2 a n i
    if v ≤ a j then put a i v
    else sift2 (put a i (a j)) n j v
  else put a i v
termination_by n+1-i
decreasing_by
  have s := (select2_spec a n i _h.1 _h.2).1
  simp only [Child,binary] at s
  omega

theorem sift2_sound (a : Mem) (n i v : Nat) (hi : 1 ≤ i) :
    Down binary n v i a (sift2 a n i v) := by
  rw [sift2]
  split
  next h =>
    have s := select2_spec a n i hi h.2
    dsimp only
    split
    next done => exact .stop (fun k c => Nat.le_trans done (s.2 k c))
    next move =>
      exact .step s.1 (Nat.lt_of_not_ge move) s.2 (sift2_sound _ n _ v (Nat.le_of_lt s.1.1))
  next h =>
    apply Down.stop
    intro k c
    simp only [Child,binary] at c
    omega
termination_by n+1-i
decreasing_by
  simp only [Child,binary] at s
  omega

def rise (d : Layout) (a : Mem) (i v : Nat) : Mem :=
  if _h : 1 < i ∧ v < a (d.parent i) then
    rise d (put a i (a (d.parent i))) (d.parent i) v
  else put a i v
termination_by i
decreasing_by exact (d.valid i _h.1).2

theorem rise_sound (d : Layout) (n : Nat) (a : Mem) (i v : Nat) :
    Up d n v i a (rise d a i v) := by
  rw [rise]
  split
  next h => exact .step h.1 h.2 (rise_sound d n _ _ v)
  next h => exact .stop (fun p => Nat.le_of_not_gt (fun q => h ⟨p,q⟩))
termination_by i
decreasing_by all_goals first | assumption | apply (d.valid i _).2; grind

-- The initial contents of the hole are never inspected by rise.
theorem rise_hole (d : Layout) (a : Mem) (i v w : Nat) :
    rise d (put a i w) i v = rise d a i v := by
  conv => lhs; rw [rise]
  conv => rhs; rw [rise]
  have e : ∀ t, put (put a i w) i t = put a i t := by
    intro t; funext k; simp [put]; split <;> simp_all
  by_cases h : 1 < i
  · simp [put_read, h, e, Nat.ne_of_lt (d.valid i h).2]
  · simp [h,e]
where
  put_read (a : Mem) (i w k : Nat) (ne : k ≠ i) : put a i w k = a k := ite_eq_right ne

theorem insert_sound (d : Layout) (a : Mem) (n v : Nat) :
    Push d n v a (rise d a (n+1) v) := by
  unfold Push extend
  rw [← rise_hole d a (n+1) v (max v (a (d.parent (n+1))))]
  exact rise_sound ..

theorem insert_same {a b : Mem} {n : Nat} (s : Same n a b) (v : Nat) :
    Same (n+1) (rise binary a (n+1) v) (rise quad b (n+1) v) :=
  push_equiv s (insert_sound ..) (insert_sound ..)

theorem extract_same {a b : Mem} {n : Nat} (s : Same (n+1) a b) :
    a 1 = b 1 ∧ Same n (sift2 a n 1 (a (n+1))) (sift4 b n 1 (b (n+1))) :=
  pop_equiv s (sift2_sound a n 1 _ (by omega)) (quad_pop b n)

#print axioms insert_same
#print axioms extract_same
end London.Quad
