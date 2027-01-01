import Std

namespace London.Quad

-- One-based heap. Keys represent unsigned (distance,node) pairs.
abbrev Mem := Nat → Nat
def put (a : Mem) (i v : Nat) : Mem := fun k => if k = i then v else a k

def tally (a : Mem) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally a x n + if a (n+1) = x then 1 else 0

theorem overwrite (a : Mem) (i v x n : Nat) (hi : 1 ≤ i) (hn : i ≤ n) :
    tally (put a i v) x n + (if a i = x then 1 else 0) =
    tally a x n + (if v = x then 1 else 0) := by
  have before : ∀ m, m < i → tally (put a i v) x m = tally a x m := by
    intro m
    induction m with
    | zero => simp [tally]
    | succ m ih =>
      intro h
      rw [tally, tally, ih (by omega)]
      simp [put, Nat.ne_of_lt h]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tally, tally]
    by_cases e : n+1 = i
    · subst i
      rw [before n (by omega)]
      simp [put, Nat.add_right_comm]
    · have h := ih (by omega)
      simp only [put, ite_eq_right e] at *
      omega

structure Layout where
  parent : Nat → Nat
  valid : ∀ k, 1 < k → 1 ≤ parent k ∧ parent k < k

def binary : Layout := ⟨fun k => k / 2, by intro k h; omega⟩
def quad : Layout := ⟨fun k => (k+2) / 4, by intro k h; omega⟩

def Ordered (d : Layout) (a : Mem) (n : Nat) :=
  ∀ k, 1 < k → k ≤ n → a (d.parent k) ≤ a k

def Child (d : Layout) (n i k : Nat) := 1 < k ∧ k ≤ n ∧ d.parent k = i

variable {d : Layout} {a b : Mem} {n i v : Nat}

theorem root_le (h : Ordered d a n) (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) :
    a 1 ≤ a i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i = 1
    · exact e ▸ Nat.le_refl _
    have p := d.valid i (by omega)
    exact Nat.le_trans (ih _ p.2 p.1 (by omega)) (h i (by omega) hi)

-- A ghost value at the current hole keeps the array ordered. Only the
-- completed array, with v installed at the final hole, is observable.
def Repair (d : Layout) (n i v : Nat) (a b : Mem) :=
  Ordered d b n ∧ ∀ x, tally b x n = tally (put a i v) x n

theorem change_hole {j : Nat} (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (ne : j ≠ i)
    (r : Repair d n j v (put a i (a j)) b) : Repair d n i v a b := by
  refine ⟨r.1, fun x => ?_⟩
  rw [r.2]
  have h := overwrite (put a i (a j)) j v x n hj hjn
  have he : put a i (a j) j = a j := ite_eq_right ne
  rw [he] at h
  have := overwrite a i (a j) x n hi hin
  have := overwrite a i v x n hi hin
  omega

theorem replace_ordered (h : Ordered d a n) (hi : 1 ≤ i) (hin : i ≤ n)
    (up : 1 < i → a (d.parent i) ≤ v)
    (down : ∀ k, Child d n i k → v ≤ a k) : Ordered d (put a i v) n := by
  intro k hk hn
  have hp := d.valid k hk
  unfold put
  split <;> split
  · omega
  · subst i; exact down k ⟨hk,hn,rfl⟩
  · subst i; exact up hk
  · exact h k hk hn

inductive Down (d : Layout) (n v : Nat) : Nat → Mem → Mem → Prop
  | stop {i : Nat} {a : Mem} (h : ∀ k, Child d n i k → v ≤ a k) : Down d n v i a (put a i v)
  | step {i : Nat} {a b : Mem} {j : Nat} (c : Child d n i j) (lt : a j < v)
      (best : ∀ k, Child d n i k → a j ≤ a k)
      (rest : Down d n v j (put a i (a j)) b) : Down d n v i a b

theorem down_sound (run : Down d n v i a b) (h : Ordered d a n)
    (hi : 1 ≤ i) (hin : i ≤ n) (bound : a i ≤ v) : Repair d n i v a b := by
  induction run with
  | stop stop =>
    exact ⟨replace_ordered h hi hin (fun p => Nat.le_trans (h _ p hin) bound) stop,
      fun _ => rfl⟩
  | @step i a b j c lt best rest ih =>
    obtain ⟨hj,hjn,e⟩ := c
    have p := d.valid j hj
    have ij := h j hj hjn
    rw [e] at ij p
    have ne : j ≠ i := by omega
    apply change_hole hi hin (by omega : 1 ≤ j) hjn ne
    apply ih (replace_ordered h hi hin (fun q => Nat.le_trans (h _ q hin) ij) best)
      (by omega) hjn
    simp [put, ne, Nat.le_of_lt lt]

inductive Up (d : Layout) (n v : Nat) : Nat → Mem → Mem → Prop
  | stop {i : Nat} {a : Mem} (h : 1 < i → a (d.parent i) ≤ v) : Up d n v i a (put a i v)
  | step {i : Nat} {a b : Mem} (hi : 1 < i) (lt : v < a (d.parent i))
      (rest : Up d n v (d.parent i) (put a i (a (d.parent i))) b) : Up d n v i a b

theorem up_sound (run : Up d n v i a b) (h : Ordered d a n)
    (hi : 1 ≤ i) (hin : i ≤ n) (bound : v ≤ a i) : Repair d n i v a b := by
  induction run with
  | stop stop =>
    refine ⟨replace_ordered h hi hin stop ?_, fun _ => rfl⟩
    rintro k ⟨hk,hn,e⟩
    rw [← e] at bound
    exact Nat.le_trans bound (h _ hk hn)
  | @step i a b big lt rest ih =>
    have p := d.valid i big
    apply change_hole hi hin p.1 (by omega) (by omega)
    apply ih (replace_ordered h hi hin (fun _ => Nat.le_refl _) ?_) p.1 (by omega)
    · simp [put, Nat.ne_of_lt p.2, Nat.le_of_lt lt]
    · rintro k ⟨hk,hn,e⟩
      have l := h k hk hn
      rw [e] at l
      exact Nat.le_trans (h _ big hin) l

theorem up_total (d : Layout) (n v i : Nat) (a : Mem) : ∃ b, Up d n v i a b := by
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    by_cases done : 1 < i → a (d.parent i) ≤ v
    · exact ⟨_, .stop done⟩
    have big : 1 < i := by apply Classical.byContradiction; intro h; exact done (fun p => False.elim (h p))
    have lt : v < a (d.parent i) := by exact Nat.lt_of_not_ge (fun le => done (fun _ => le))
    obtain ⟨b,r⟩ := ih _ (d.valid i big).2 (put a i (a (d.parent i)))
    exact ⟨b, .step big lt r⟩

theorem down_total (d : Layout) (n v i : Nat) (a : Mem) : ∃ b, Down d n v i a b := by
  by_cases done : ∀ k, Child d n i k → v ≤ a k
  · exact ⟨_, .stop done⟩
  have least : ∀ t, (∃ k, Child d n i k ∧ a k < t) →
      ∃ j, Child d n i j ∧ a j < t ∧ ∀ k, Child d n i k → a j ≤ a k := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      rintro ⟨j,c,l⟩
      by_cases e : ∃ k, Child d n i k ∧ a k < a j
      · obtain ⟨k,h,u,p⟩ := ih _ l e
        exact ⟨k,h,by omega,p⟩
      exact ⟨j,c,l,fun k h => Nat.le_of_not_gt (fun g => e ⟨k,h,g⟩)⟩
  obtain ⟨j,c,lt,best⟩ := least v (by
    apply Classical.byContradiction
    exact fun p => done (fun k h => Nat.le_of_not_gt (fun g => p ⟨k,h,g⟩)))
  have p := (d.valid j c.1).2
  have e := c.2.2
  have hn := c.2.1
  obtain ⟨b,r⟩ := down_total d n v j (put a i (a j))
  exact ⟨b,.step c lt best r⟩
termination_by n-i
decreasing_by omega

-- The new leaf is initially a hole. Give it a ghost key large enough for
-- both its parent and the incoming value, without reading uninitialized data.
def extend (d : Layout) (n v : Nat) (a : Mem) :=
  put a (n+1) (max v (a (d.parent (n+1))))

def Push (d : Layout) (n v : Nat) (a b : Mem) :=
  Up d (n+1) v (n+1) (extend d n v a) b

def Pop (d : Layout) (n : Nat) (a b : Mem) :=
  Down d n (a (n+1)) 1 a b

theorem push_sound (h : Ordered d a n) (r : Push d n v a b) :
    Ordered d b (n+1) ∧ ∀ x, tally b x (n+1) = tally a x n + if v = x then 1 else 0 := by
  have ho : Ordered d (extend d n v a) (n+1) := by
    intro k hk hn
    have p := d.valid k hk
    by_cases e : k = n+1
    · subst k
      simp [extend, put, Nat.ne_of_lt p.2]; omega
    have l := h k hk (by omega)
    simp [extend, put, e, show d.parent k ≠ n+1 by omega, l]
  have u := up_sound r ho (by omega) (by omega) (by simp [extend,put]; omega)
  refine ⟨u.1, fun x => ?_⟩
  rw [u.2, show put (extend d n v a) (n+1) v = put a (n+1) v by
    funext k; simp [extend,put]; split <;> simp_all]
  have t := overwrite a (n+1) v x (n+1) (by omega) (by omega)
  conv at t => rhs; lhs; rw [tally]
  omega

theorem pop_sound (h : Ordered d a (n+1)) (r : Pop d n a b) :
    Ordered d b n ∧ ∀ x, tally b x n + (if a 1 = x then 1 else 0) = tally a x (n+1) := by
  cases n with
  | zero => exact ⟨fun k hk hn => by omega, fun x => by simp [tally]⟩
  | succ n =>
    have u := down_sound r (fun k hk hn => h k hk (by omega)) (by omega) (by omega)
      (root_le h _ (by omega) (by omega))
    refine ⟨u.1, fun x => ?_⟩
    rw [u.2]
    conv => rhs; rw [tally]
    exact overwrite a 1 _ x _ (by omega) (by omega)

def Same (n : Nat) (a b : Mem) :=
  Ordered binary a n ∧ Ordered quad b n ∧ ∀ x, tally a x n = tally b x n

theorem push_equiv {a' b' : Mem} (s : Same n a b)
    (l : Push binary n v a a') (r : Push quad n v b b') : Same (n+1) a' b' := by
  have p := push_sound s.1 l
  have q := push_sound s.2.1 r
  exact ⟨p.1,q.1,fun x => by rw [p.2,q.2,s.2.2]⟩

theorem occurs (a : Mem) (x n : Nat) :
    0 < tally a x n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero => simp [tally]; intros; omega
  | succ n ih =>
    rw [tally]
    constructor
    · intro h
      by_cases e : a (n+1) = x
      · exact ⟨_,by omega,by omega,e⟩
      obtain ⟨i,l,u,g⟩ := ih.mp (by simp [e] at h; exact h)
      exact ⟨i,l,by omega,g⟩
    · rintro ⟨i,l,u,g⟩
      by_cases e : i = n+1
      · subst i; simp [g]
      have := ih.mpr ⟨i,l,by omega,g⟩
      omega

theorem pop_equiv {a' b' : Mem} (s : Same (n+1) a b)
    (l : Pop binary n a a') (r : Pop quad n b b') : a 1 = b 1 ∧ Same n a' b' := by
  have eq : a 1 = b 1 := by
    apply Nat.le_antisymm
    · obtain ⟨i,lo,hi,e⟩ := (occurs a (b 1) (n+1)).mp (by
        rw [s.2.2]; exact (occurs ..).mpr ⟨1,by omega,by omega,rfl⟩)
      exact e ▸ root_le s.1 i lo hi
    · obtain ⟨i,lo,hi,e⟩ := (occurs b (a 1) (n+1)).mp (by
        rw [← s.2.2]; exact (occurs ..).mpr ⟨1,by omega,by omega,rfl⟩)
      exact e ▸ root_le s.2.1 i lo hi
  have p := pop_sound s.1 l
  have q := pop_sound s.2.1 r
  refine ⟨eq,p.1,q.1,fun x => ?_⟩
  have h := p.2 x
  rw [eq,s.2.2] at h
  exact Nat.add_right_cancel (h.trans (q.2 x).symm)

#print axioms push_equiv
#print axioms pop_equiv
end London.Quad
