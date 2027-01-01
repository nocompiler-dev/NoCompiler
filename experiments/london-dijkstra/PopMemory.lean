import PopSteps
namespace London.Pop
open NoCompiler NoCompiler.ISA.AArch64 Arm64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
abbrev w := BitVec.ofNat 64
abbrev size (s : State) := (n s).toNat
def atKey (s : State) (m : Memory) (i : Nat) := key s m (w i)

structure Safe (s : State) (m : Memory) (A : Quad.Mem) : Prop where
  small : size s < 2^60
  cap : size s + 1 < (len s).toNat
  rd : ∀ k, k ≤ size s + 1 → m.canRead (addr s (w k)) 8 = true
  wr : ∀ k, 1 ≤ k → k ≤ size s+1 → m.canWrite (addr s (w k)) 8 = true
  read : ∀ k, k ≤ size s + 1 → (atKey s m k).toNat = A k
  last : A (size s + 1) = (tail s).toNat
  frame : ∀ x : W, (∀ k, 1 ≤ k → k ≤ size s+1 → ∀ b : W, b < 8 →
    x ≠ addr s (w k) + b) → m.read8 x = s.mem.read8 x

theorem same (m : Memory) (a v : W) : (m.write64 a v).read64 a = v := by
  simp only [Memory.read64, Memory.write64, Adequacy.read8_write8]
  simp
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem apart (b i k x y : W) (ne : i ≠ k) (hi : i ≤ 0x1000000000000000)
    (hk : k ≤ 0x1000000000000000) (hx : x < 8) (hy : y < 8) :
    b + (k <<< 3) + x ≠ b + (i <<< 3) + y := by bv_omega

variable {s : State} {m : Memory} {A : Quad.Mem} {i : Nat}
theorem Safe.store (h : Safe s m A) (lo : 1 ≤ i) (hi : i ≤ size s+1) (v : W) (keep : i = size s+1 → v = tail s) :
    Safe s (m.write64 (addr s (w i)) v) (Quad.put A i v.toNat) := by
  have hs := h.small
  refine ⟨h.small,h.cap,fun k hk => canRead_write64 (h.rd k hk),
    fun k l u => canWrite_write64 (h.wr k l u),?_,?_,?_⟩
  · intro k hk
    by_cases e : k = i
    · subst k
      simp [atKey,key,same,Quad.put]
    have byte (x : W) (hx : x < 8) :
        (m.write64 (addr s (w i)) v).read8 (addr s (w k) + x) =
        m.read8 (addr s (w k) + x) := by
      apply Adequacy.read8_writeSized m .X64
      intro y hy
      change y < 8 at hy
      have he : w i ≠ w k := by
        intro eq
        have := congrArg BitVec.toNat eq
        simp [w] at this
        omega
      exact apart _ _ _ _ _ he (by simp [BitVec.le_def,w]; omega)
        (by simp [BitVec.le_def,w]; omega) hx (by simp [BitVec.lt_def]; omega)
    rw [Quad.put,ite_eq_right e,← h.read k hk]
    unfold atKey key Memory.read64
    simp only [byte 0#64 (by decide), byte 1#64 (by decide), byte 2#64 (by decide),
      byte 3#64 (by decide), byte 4#64 (by decide), byte 5#64 (by decide),
      byte 6#64 (by decide), byte 7#64 (by decide)]
  · by_cases e : i = size s+1
    · simp [Quad.put,e,keep e]
    · simp [Quad.put,Ne.symm e,h.last]
  · intro x hx
    rw [← h.frame x hx]
    apply Adequacy.read8_writeSized m .X64
    intro y hy
    change y < 8 at hy
    exact hx i lo hi _ (by simp [BitVec.lt_def];omega)

def Exit (s : State) (B : Quad.Mem) (y : State) :=
  ∃ f m a j c d e z p q r t, Safe s m B ∧
    y = S s 0x225910 f m a j c d e z p q r t (w32 (s.regs.read 8))

def Path (s : State) (code : Code) (layout : Quad.Layout) (A : Quad.Mem) (i : Nat)
    (x : State) :=
  ∃ B y, Quad.Down layout (size s) (tail s).toNat i A B ∧ Exit s B y ∧ Go code x y

variable {code : Code} {layout : Quad.Layout} {x y : State}
theorem back (g : Go code x y) (h : Path s code layout A i y) :
    Path s code layout A i x := by
  obtain ⟨B,endSt,down,post,go⟩ := h
  exact ⟨B,endSt,down,post,g.trans go⟩

theorem promote {k : Nat} (c : Quad.Child layout (size s) i k)
    (lt : A k < (tail s).toNat) (best : ∀ l, Quad.Child layout (size s) i l → A k ≤ A l)
    (h : Path s code layout (Quad.put A i (A k)) k x) : Path s code layout A i x := by
  obtain ⟨B,endSt,down,post,go⟩ := h
  exact ⟨B,endSt,.step c lt best down,post,go⟩

theorem w_lt {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    w a < w b ↔ a < b := by simp [BitVec.lt_def,w,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem carry (x y : W) : (ConditionHolds .CS (cmp x y) = true) = (¬ x < y) := by
  rw [cs]; by_cases h : x < y <;> simp [h]
theorem higher (x y : W) : (ConditionHolds .HI (cmp x y) = true) = (¬ x ≤ y) := by
  have e : ConditionHolds .HI (cmp x y) = !ConditionHolds .LS (cmp x y) := by
    change _ = !(!ConditionHolds .HI (cmp x y))
    rw [Bool.not_not]
  rw [e,ls]; by_cases h : x ≤ y <;> simp [h]

variable {j c d e z p q r t u : W} {f : PState}

theorem finishB (h : Safe s m A) (lo : 1 ≤ i) (hi : i ≤ size s+1)
    (stop : ∀ k, Quad.Child layout (size s) i k → (tail s).toNat ≤ A k) :
    Path s orig layout A i (S s 0x225900 f m (w i) j c d e z p q r t u) := by
  have lt : w i < len s := by
    have cap := h.cap
    simp [w,BitVec.lt_def]; omega
  apply back (B900.trans B904)
  simp only [carry,lt,not_true,↓reduceIte]
  refine ⟨_,_,.stop stop,?_,B908.trans (B90c (h.wr i lo hi))⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,h.store lo hi _ (fun _ => rfl),rfl⟩

theorem finishQ (h : Safe s m A) (lo : 1 ≤ i) (hi : i ≤ size s+1)
    (stop : ∀ k, Quad.Child layout (size s) i k → (tail s).toNat ≤ A k) :
    Path s opt layout A i (S s 0x225900 f m (w i) j c d e z p q r t u) := by
  have lt : w i < len s := by
    have cap := h.cap
    simp [w,BitVec.lt_def]; omega
  apply back (Q900.trans Q904)
  simp only [carry,lt,not_true,↓reduceIte]
  refine ⟨_,_,.stop stop,?_,Q908.trans (Q90c (h.wr i lo hi))⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,h.store lo hi _ (fun _ => rfl),rfl⟩
end London.Pop
