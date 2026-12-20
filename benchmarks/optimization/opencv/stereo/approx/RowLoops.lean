import RowProgress

/-! Composition of decoded vector and scalar projection iterations. The
per-head contract contains the data/range and memory permissions; progress,
output footprint, preservation of prior results, and exact loop exit are
proved rather than assumed. -/
namespace StereoApprox.Row
open Arm64 NoCompiler
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def runN (step : Arm64.State → Arm64.State) : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n+1, s => runN step n (step s)

def Admitted (left right : Arm64.State → Arm64.State) (contract : Arm64.State → Arm64.State → Prop) :
    Nat → Arm64.State → Arm64.State → Prop
  | 0, _, _ => True
  | n+1, l, r => contract l r ∧ Admitted left right contract n (left l) (right r)

def vBase (s : Arm64.State) := s.regs.read 12
def sBase (s : Arm64.State) := s.regs.read 11 + (-8#64)
def vCount (s : Arm64.State) := s.regs.read 13
def sCount64 (s : Arm64.State) := s.regs.read 8
def sCount32 (s : Arm64.State) := s.regs.read 9

structure PhaseFrame (base count : Arm64.State → BitVec 64) (stride delta : Nat)
    (head exit : BitVec 64) (s t : Arm64.State) : Prop where
  base_next : base t = base s + BitVec.ofNat 64 stride
  count_next : count t = count s - BitVec.ofNat 64 delta
  pc_next : t.pc = if count s = BitVec.ofNat 64 delta then exit else head
  status : t.status = s.status
  live : ∀ j : BitVec 5, (j=0 ∨ j=1 ∨ j=2) → t.readVReg128 j = s.readVReg128 j
  other : ∀ p, stride ≤ (p-base s).toNat → t.mem.read8 p = s.mem.read8 p

private theorem read_reg_write (f : RegFile) (r d : BitVec 5) (v : BitVec 64) :
    (f.write d v).read r = if r=d then v else f.read r := rfl

theorem vector64_phase_frame (s : Arm64.State) (hpc : s.pc = 0x105cc#64)
    (h : BlockFrame s (execWords vector64Block s) 10 11 12 16 48 84 (vBase s)) :
    PhaseFrame vBase vCount 48 4 0x105cc 0x10628 s (execWords vector64Iteration s) := by
  have H := vector64_iteration_frame s hpc h
  refine ⟨?_, ?_, H.pc, H.status, H.live, H.other⟩
  · unfold vBase
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    rfl
  · unfold vCount
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    rfl

theorem vector32_phase_frame (s : Arm64.State) (hpc : s.pc = 0x106c4#64)
    (h : BlockFrame s (execWords vector32Block s) 10 11 12 16 48 28 (vBase s)) :
    PhaseFrame vBase vCount 48 4 0x106c4 0x106e8 s (execWords vector32Iteration s) := by
  have H := vector32_iteration_frame s hpc h
  refine ⟨?_, ?_, H.pc, H.status, H.live, H.other⟩
  · unfold vBase
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    rfl
  · unfold vCount
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    rfl

theorem scalar64_phase_frame (s : Arm64.State) (hpc : s.pc = 0x1064c#64)
    (h : BlockFrame s (execWords scalar64Block s) 12 10 11 4 12 48 (sBase s)) :
    PhaseFrame sBase sCount64 12 1 0x1064c 0x10684 s (execWords scalar64Iteration s) := by
  have H := scalar64_iteration_frame s hpc h
  refine ⟨?_, ?_, H.pc, H.status, H.live, H.other⟩
  · unfold sBase
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    bv_omega
  · unfold sCount64
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    rfl

theorem scalar32_phase_frame (s : Arm64.State) (hpc : s.pc = 0x1070c#64)
    (h : BlockFrame s (execWords scalar32Block s) 10 8 11 4 12 32 (sBase s)) :
    PhaseFrame sBase sCount32 12 1 0x1070c 0x10734 s (execWords scalar32Iteration s) := by
  have H := scalar32_iteration_frame s hpc h
  refine ⟨?_, ?_, H.pc, H.status, H.live, H.other⟩
  · unfold sBase
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    bv_omega
  · unfold sCount32
    rw [H.regs]
    simp (config := {decide := true}) only [read_reg_write, ite_false, ite_true]
    rfl

private theorem add_offsets (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i+j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem shifted_outside (base p : BitVec 64) (stride n : Nat)
    (hsize : stride*(n+1) < 2^64) (h : stride*(n+1) ≤ (p-base).toNat) :
    stride*n ≤ (p - (base + BitVec.ofNat 64 stride)).toNat := by
  have he : p - (base+BitVec.ofNat 64 stride) = (p-base)-BitVec.ofNat 64 stride := by bv_omega
  rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hh := (p-base).isLt
  rw [Nat.mul_succ] at hsize h
  have hs : stride < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hs]
  omega

private theorem previous_outside (base : BitVec 64) (stride n i : Nat)
    (hsize : stride*(n+1) < 2^64) (hi : i < stride) :
    stride*n ≤ (base + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 stride)).toNat := by
  have he : base + BitVec.ofNat 64 i - (base+BitVec.ofNat 64 stride) = BitVec.ofNat 64 i-BitVec.ofNat 64 stride := by bv_omega
  rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mul_succ] at hsize
  have hs : stride < 2^64 := by omega
  have hi' : i < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hi']
  omega

private theorem read32_preserved (a b : Arm64.Memory) (p : BitVec 64)
    (h : ∀ j < 4, a.read8 (p+BitVec.ofNat 64 j) = b.read8 (p+BitVec.ofNat 64 j)) :
    a.read32 p = b.read32 p := by
  unfold Arm64.Memory.read32
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- A pair of phases with identical output bases and the specified byte stride.
The final output relation covers all words in the completed prefix and all
other bytes preserve their own initial values. -/
structure PhaseResult (baseL baseR countL countR : Arm64.State → BitVec 64)
    (words delta : Nat) (exitL exitR : BitVec 64) (n : Nat) (l r l' r' : Arm64.State) : Prop where
  baseL_next : baseL l' = baseL l + BitVec.ofNat 64 (4*words*n)
  baseR_next : baseR r' = baseR r + BitVec.ofNat 64 (4*words*n)
  countL_zero : countL l' = 0
  countR_zero : countR r' = 0
  pcL : l'.pc = if n = 0 then l.pc else exitL
  pcR : r'.pc = if n = 0 then r.pc else exitR
  statusL : l'.status = l.status
  statusR : r'.status = r.status
  liveL : ∀ j : BitVec 5, (j=0 ∨ j=1 ∨ j=2) → l'.readVReg128 j = l.readVReg128 j
  liveR : ∀ j : BitVec 5, (j=0 ∨ j=1 ∨ j=2) → r'.readVReg128 j = r.readVReg128 j
  otherL : ∀ p, 4*words*n ≤ (p-baseL l).toNat → l'.mem.read8 p = l.mem.read8 p
  otherR : ∀ p, 4*words*n ≤ (p-baseR r).toNat → r'.mem.read8 p = r.mem.read8 p
  outputs : ∀ j < words*n, Near (l'.mem.read32 (baseL l+BitVec.ofNat 64 (4*j)))
    (r'.mem.read32 (baseR r+BitVec.ofNat 64 (4*j)))

/-- Generic finite phase induction. The two machines may use different program
counters and register assignments, provided each decoded step has the proved
frame and per-word bound. -/
theorem phase_equiv (f g : Arm64.State → Arm64.State) (C : Arm64.State → Arm64.State → Prop)
    (baseL baseR countL countR : Arm64.State → BitVec 64)
    (words delta : Nat) (headL headR exitL exitR : BitVec 64)
    (hd : 0 < delta) (hw : 0 < words)
    (frameL : ∀ l r, C l r → l.pc = headL → PhaseFrame baseL countL (4*words) delta headL exitL l (f l))
    (frameR : ∀ l r, C l r → r.pc = headR → PhaseFrame baseR countR (4*words) delta headR exitR r (g r))
    (near : ∀ l r, C l r → ∀ j < words, Near ((f l).mem.read32 (baseL l+BitVec.ofNat 64 (4*j)))
      ((g r).mem.read32 (baseR r+BitVec.ofNat 64 (4*j))))
    (n : Nat) (l r : Arm64.State) (hs : 4*words*n < 2^64) (hcount : delta*n < 2^64)
    (hcl : countL l = BitVec.ofNat 64 (delta*n)) (hcr : countR r = BitVec.ofNat 64 (delta*n))
    (hpl : 0<n → l.pc = headL) (hpr : 0<n → r.pc = headR)
    (hvalid : Admitted f g C n l r) :
    PhaseResult baseL baseR countL countR words delta exitL exitR n l r (runN f n l) (runN g n r) := by
  induction n generalizing l r with
  | zero =>
    exact ⟨by simp [runN], by simp [runN], hcl, hcr, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ h => by omega⟩
  | succ n ih =>
    let l1 := f l
    let r1 := g r
    have fl := frameL l r hvalid.1 (hpl (by omega))
    have fr := frameR l r hvalid.1 (hpr (by omega))
    have hn : delta*n < 2^64 := by rw [Nat.mul_succ] at hcount; omega
    have hs' : 4*words*n < 2^64 := by rw [Nat.mul_succ] at hs; omega
    have hdl : countL l1 = BitVec.ofNat 64 (delta*n) := by
      rw [fl.count_next,hcl,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
    have hdr : countR r1 = BitVec.ofNat 64 (delta*n) := by
      rw [fr.count_next,hcr,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
    have neq : n ≠ 0 → BitVec.ofNat 64 (delta*(n+1)) ≠ BitVec.ofNat 64 delta := by
      intro hn0 he
      have H := congrArg BitVec.toNat he
      have hd64 : delta < 2^64 := by rw [Nat.mul_succ] at hcount; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcount, Nat.mod_eq_of_lt hd64] at H
      rw [Nat.mul_succ] at H
      have : 0 < delta*n := Nat.mul_pos hd (by omega)
      omega
    have pl : 0<n → l1.pc = headL := by intro hn0; rw [fl.pc_next,hcl,ite_eq_right (neq (by omega))]
    have pr : 0<n → r1.pc = headR := by intro hn0; rw [fr.pc_next,hcr,ite_eq_right (neq (by omega))]
    have ih' := ih l1 r1 hs' hn hdl hdr pl pr hvalid.2
    change PhaseResult baseL baseR countL countR words delta exitL exitR (n+1) l r (runN f n l1) (runN g n r1)
    refine ⟨?_, ?_, ih'.countL_zero, ih'.countR_zero, ?_, ?_, ih'.statusL.trans fl.status,
      ih'.statusR.trans fr.status, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ih'.baseL_next, fl.base_next, add_offsets, Nat.mul_succ, Nat.add_comm]
    · rw [ih'.baseR_next, fr.base_next, add_offsets, Nat.mul_succ, Nat.add_comm]
    · rw [ih'.pcL]
      by_cases h : n = 0
      · subst n; simp only [ite_true, Nat.zero_add, Nat.one_ne_zero, ite_false]; rw [fl.pc_next, hcl]; simp
      · simp [h]
    · rw [ih'.pcR]
      by_cases h : n = 0
      · subst n; simp only [ite_true, Nat.zero_add, Nat.one_ne_zero, ite_false]; rw [fr.pc_next, hcr]; simp
      · simp [h]
    · intro j hj; exact (ih'.liveL j hj).trans (fl.live j hj)
    · intro j hj; exact (ih'.liveR j hj).trans (fr.live j hj)
    · intro p hp
      have h0 : 4*words ≤ (p-baseL l).toNat := by rw [Nat.mul_succ] at hp; omega
      have h1 : 4*words*n ≤ (p-baseL l1).toNat := by rw [fl.base_next]; exact shifted_outside _ _ _ _ hs hp
      exact (ih'.otherL p h1).trans (fl.other p h0)
    · intro p hp
      have h0 : 4*words ≤ (p-baseR r).toNat := by rw [Nat.mul_succ] at hp; omega
      have h1 : 4*words*n ≤ (p-baseR r1).toNat := by rw [fr.base_next]; exact shifted_outside _ _ _ _ hs hp
      exact (ih'.otherR p h1).trans (fr.other p h0)
    · intro j hj
      by_cases hfirst : j < words
      · have hL : (runN f n l1).mem.read32 (baseL l+BitVec.ofNat 64 (4*j)) = l1.mem.read32 (baseL l+BitVec.ofNat 64 (4*j)) := by
          apply read32_preserved; intro i hi
          apply ih'.otherL
          rw [add_offsets, fl.base_next]
          exact previous_outside _ _ _ _ hs (by omega)
        have hR : (runN g n r1).mem.read32 (baseR r+BitVec.ofNat 64 (4*j)) = r1.mem.read32 (baseR r+BitVec.ofNat 64 (4*j)) := by
          apply read32_preserved; intro i hi
          apply ih'.otherR
          rw [add_offsets, fr.base_next]
          exact previous_outside _ _ _ _ hs (by omega)
        rw [hL,hR]
        exact near l r hvalid.1 j hfirst
      · have hj' : j-words < words*n := by rw [Nat.mul_succ] at hj; omega
        have he : 4*j = 4*words+4*(j-words) := by omega
        have hl : baseL l+BitVec.ofNat 64 (4*j) = baseL l1+BitVec.ofNat 64 (4*(j-words)) := by rw [fl.base_next, add_offsets, ← he]
        have hr : baseR r+BitVec.ofNat 64 (4*j) = baseR r1+BitVec.ofNat 64 (4*(j-words)) := by rw [fr.base_next, add_offsets, ← he]
        rw [hl,hr]
        exact ih'.outputs _ hj'

def vectorLeft := execWords vector64Iteration
def vectorRight := execWords vector32Iteration
def scalarLeft := execWords scalar64Iteration
def scalarRight := execWords scalar32Iteration

/-- Complete vector phase for `n` four-pixel groups, including its final exit. -/
theorem vector_phase_equiv (n : Nat) (l r : Arm64.State)
    (hs : 48*n < 2^64) (hc : 4*n < 2^64)
    (hl : vCount l = BitVec.ofNat 64 (4*n)) (hr : vCount r = BitVec.ofNat 64 (4*n))
    (hpl : 0<n → l.pc = 0x105cc#64) (hpr : 0<n → r.pc = 0x106c4#64)
    (h : Admitted vectorLeft vectorRight VectorContract n l r) :
    PhaseResult vBase vBase vCount vCount 12 4 0x10628 0x106e8 n l r
      (runN vectorLeft n l) (runN vectorRight n r) := by
  apply phase_equiv vectorLeft vectorRight VectorContract vBase vBase vCount vCount 12 4
    0x105cc 0x106c4 0x10628 0x106e8 (by decide) (by decide) _ _ _ n l r hs hc hl hr hpl hpr h
  · intro a b h hp
    exact vector64_phase_frame a hp (vector64_block_frame a h.leftW h.leftX h.leftOut)
  · intro a b h hp
    exact vector32_phase_frame b hp (vector32_block_frame b h.rightW h.rightX h.rightOut)
  · intro a b h j hj
    have hi : j/3 < 4 := by omega
    have hrem : j%3 < 3 := by omega
    have H := vector_iteration_near a b h (j/3) hi (j%3) hrem
    have he : 12*(j/3)+4*(j%3) = 4*j := by omega
    rw [he] at H
    exact H

/-- Complete scalar phase for `n` pixels, including its actual branch exit. -/
theorem scalar_phase_equiv (n : Nat) (l r : Arm64.State)
    (hs : 12*n < 2^64) (hc : n < 2^64)
    (hl : sCount64 l = BitVec.ofNat 64 n) (hr : sCount32 r = BitVec.ofNat 64 n)
    (hpl : 0<n → l.pc = 0x1064c#64) (hpr : 0<n → r.pc = 0x1070c#64)
    (h : Admitted scalarLeft scalarRight ScalarContract n l r) :
    PhaseResult sBase sBase sCount64 sCount32 3 1 0x10684 0x10734 n l r
      (runN scalarLeft n l) (runN scalarRight n r) := by
  apply phase_equiv scalarLeft scalarRight ScalarContract sBase sBase sCount64 sCount32 3 1
    0x1064c 0x1070c 0x10684 0x10734 (by decide) (by decide) _ _ _ n l r hs (by simpa using hc)
    (by simpa using hl) (by simpa using hr) hpl hpr h
  · intro a b h hp
    exact scalar64_phase_frame a hp (scalar64_block_frame a h.leftW h.leftX h.leftOutXY h.leftOutZ)
  · intro a b h hp
    exact scalar32_phase_frame b hp (scalar32_block_frame b h.rightW h.rightX h.rightOutX h.rightOutY h.rightOutZ)
  · intro a b h c hc
    exact scalar_iteration_near a b h c hc

end StereoApprox.Row
