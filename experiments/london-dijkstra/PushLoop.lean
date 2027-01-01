import PushSteps
namespace London.Push
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
structure Buffer (s : State) (m : Memory) (A : Quad.Mem) : Prop where
  small : size s < 2^60
  cap : size s < (len s).toNat
  rd : ∀ k, k ≤ size s → m.canRead (addr s (w k)) 8 = true
  wr : ∀ k, 1 ≤ k → k ≤ size s → m.canWrite (addr s (w k)) 8 = true
  read : ∀ k, k ≤ size s → (atKey s m k).toNat = A k
  frame : ∀ x : W, (∀ k, 1 ≤ k → k ≤ size s → ∀ b : W, b < 8 →
    x ≠ addr s (w k) + b) → m.read8 x = s.mem.read8 x

variable {s : State} {m : Memory} {A : Quad.Mem} {i : Nat}
theorem Buffer.store (h : Buffer s m A) (lo : 1 ≤ i) (hi : i ≤ size s) (v : W) :
    Buffer s (m.write64 (addr s (w i)) v) (Quad.put A i v.toNat) := by
  have hs := h.small
  refine ⟨h.small,h.cap,fun k hk => canRead_write64 (h.rd k hk),
    fun k l u => canWrite_write64 (h.wr k l u),?_,?_⟩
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
  · intro x hx
    rw [← h.frame x hx]
    apply Adequacy.read8_writeSized m .X64
    intro y hy
    change y < 8 at hy
    exact hx i lo hi _ (by simp [BitVec.lt_def];omega)

variable {f : PState} {j c d e : W}

theorem Buffer.fit (h : Buffer s m A) (hi : i ≤ size s) : w i < len s := by
  have := h.cap
  simp [w,BitVec.lt_def]; omega

theorem Buffer.test (h : Buffer s m A) (hi : i ≤ size s) :
    key s m (w i) ≤ count s ↔ A i ≤ (count s).toNat := by
  rw [← h.read i hi]; rfl

theorem Buffer.move (h : Buffer s m A) {k : Nat} (lo : 1 ≤ i) (hi : i ≤ size s)
    (hk : k ≤ size s) :
    Buffer s (m.write64 (addr s (w i)) (key s m (w k))) (Quad.put A i (A k)) := by
  have st := h.store lo hi (atKey s m k)
  rw [h.read k hk] at st
  exact st

abbrev X (s : State) (pc : W) (f : PState) (m : Memory) (j c d e : W) :=
  S s pc f m (count s) j c d e (s.regs.read 0) (s.regs.read 1)
    (s.regs.read 2) (s.regs.read 3) (s.regs.read 4) (s.regs.read 19)

def Post (s : State) (pc : W) (B : Quad.Mem) (y : State) :=
  ∃ f m j c d e, Buffer s m B ∧ y = X s pc f m j c d e ∧
    (pc = 0x225a58 → d = s.regs.read 13) ∧ (pc = 0x225a80 → e = s.regs.read 14)

abbrev Bin (s : State) (B : Quad.Mem) := Exec left NoCompiler.Perm.top DB (Post s 0x225a80 B)
abbrev Four (s : State) (B : Quad.Mem) := Exec right NoCompiler.Perm.top DQ (Post s 0x225a58 B)

theorem finishBin (h : Buffer s m A) (lo : 1 ≤ i) (hi : i ≤ size s) :
    Bin s (Quad.put A i (count s).toNat)
      (X s 0x225a74 f m (w i) c d (s.regs.read 14)) := by
  apply (B74.trans B78) _
  simp only [carry,h.fit hi,not_true,↓reduceIte]
  apply B7c (h.wr i lo hi) _
  have out : ¬ DB.mem 0x225a80 := by decide
  exact .done ⟨fun p => out p.1,_,_,_,_,_,_,h.store lo hi _,rfl,
    fun eq => False.elim ((by decide : (0x225a80 : W) ≠ 0x225a58) eq),fun _ => rfl⟩

theorem finishFour (h : Buffer s m A) (lo : 1 ≤ i) (hi : i ≤ size s) :
    Four s (Quad.put A i (count s).toNat)
      (X s 0x225a54 f m (w i) c (s.regs.read 13) e) := by
  apply Q54 (h.wr i lo hi) _
  have out : ¬ DQ.mem 0x225a58 := by decide
  exact .done ⟨fun p => out p.1,_,_,_,_,_,_,h.store lo hi _,rfl,fun _ => rfl,
    fun eq => False.elim ((by decide : (0x225a58 : W) ≠ 0x225a80) eq)⟩

theorem parent2 (i : Nat) (hi : i < 2^60) :
    w i >>> 1 = w (Quad.binary.parent i) := by
  apply BitVec.eq_of_toNat_eq
  simp [w,Quad.binary,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem parent4 (i : Nat) (hi : i < 2^60) :
    (w i + 2) >>> 2 = w (Quad.quad.parent i) := by
  apply BitVec.eq_of_toNat_eq
  simp [w,Quad.quad,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem bin_loop {i : Nat} {m : Memory} {A : Quad.Mem} {f : PState} {j d : W}
    (h : Buffer s m A) (lo : 1 < i) (hi : i ≤ size s) :
    Bin s (Quad.rise Quad.binary A i (count s).toNat)
      (X s 0x225a3c f m j (w i) d (s.regs.read 14)) := by
  let k := Quad.binary.parent i
  have hk : 1 ≤ k ∧ k < i := Quad.binary.valid i lo
  have small := h.small
  have fit : k ≤ size s := by omega
  apply B3c _
  rw [parent2 i (by omega)]
  apply (B40.trans B44) _
  simp only [carry,h.fit (show Quad.binary.parent i ≤ size s from fit),not_true,↓reduceIte]
  apply (B48 (h.rd _ fit)).trans (B4c.trans B50) _
  rw [Quad.rise]
  by_cases stop : A k ≤ (count s).toNat
  · have no : ¬(1 < i ∧ (count s).toNat < A k) := by omega
    simp only [ls,h.test fit,stop,decide_true,↓reduceIte]
    erw [dite_eq_right no]
    exact B70 _ (finishBin h (by omega) hi)
  have move : 1 < i ∧ (count s).toNat < A k := by omega
  simp only [ls,h.test fit,stop,decide_false,Bool.false_eq_true,↓reduceIte]
  erw [dite_eq_left move]
  apply (B54.trans B58) _
  simp only [carry,h.fit hi,not_true,↓reduceIte]
  apply (B5c.trans ((B60 (h.wr _ (by omega) hi)).trans (B64.trans B68))) _
  have next := h.move (by omega) hi fit
  have test : w i ≤ 3 ↔ i ≤ 3 := by simp [w,BitVec.le_def]; omega
  by_cases more : i ≤ 3
  · simp only [higher,test,more,not_true,↓reduceIte]
    have last : k = 1 := by simp [k,Quad.binary]; omega
    rw [Quad.rise]
    simp only [show ¬1 < Quad.binary.parent i by change ¬1 < k; omega,
      false_and,↓reduceDIte]
    exact B6c _ (finishBin next hk.1 fit)
  · simp only [higher,test,more,not_false_eq_true,↓reduceIte]
    exact bin_loop next (by change 1 < k; simp [k,Quad.binary];omega) fit
termination_by i
decreasing_by exact hk.2

theorem four_loop {i : Nat} {m : Memory} {A : Quad.Mem} {f : PState} {c e : W}
    (h : Buffer s m A) (lo : 1 < i) (hi : i ≤ size s) :
    Four s (Quad.rise Quad.quad A i (count s).toNat)
      (X s 0x225a30 f m (w i) c (s.regs.read 13) e) := by
  let k := Quad.quad.parent i
  have hk : 1 ≤ k ∧ k < i := Quad.quad.valid i lo
  have small := h.small
  have fit : k ≤ size s := by omega
  apply (Q30.trans Q34) _
  rw [parent4 i (by omega)]
  apply (Q38 (h.rd _ fit)).trans (Q3c.trans Q40) _
  rw [Quad.rise]
  by_cases stop : A k ≤ (count s).toNat
  · have no : ¬(1 < i ∧ (count s).toNat < A k) := by omega
    simp only [ls,h.test fit,stop,decide_true,↓reduceIte]
    erw [dite_eq_right no]
    exact finishFour h (by omega) hi
  have move : 1 < i ∧ (count s).toNat < A k := by omega
  simp only [ls,h.test fit,stop,decide_false,Bool.false_eq_true,↓reduceIte]
  erw [dite_eq_left move]
  apply (Q44 (h.wr _ (by omega) hi)).trans (Q48.trans (Q4c.trans Q50)) _
  have next := h.move (by omega) hi fit
  have test : w k ≤ 1 ↔ k ≤ 1 := by simp [w,BitVec.le_def]; omega
  by_cases more : k ≤ 1
  · simp only [higher,test,more,not_true,↓reduceIte]
    rw [Quad.rise]
    simp only [show ¬1 < Quad.quad.parent i by change ¬1 < k; omega,
      false_and,↓reduceDIte]
    exact finishFour next hk.1 fit
  · simp only [higher,test,more,not_false_eq_true,↓reduceIte]
    exact four_loop next (by omega) fit
termination_by i
decreasing_by exact hk.2

#print axioms bin_loop
#print axioms four_loop
end London.Push
