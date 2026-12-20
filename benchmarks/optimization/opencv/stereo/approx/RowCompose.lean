import RowSetup

namespace StereoApprox.Row
open Arm64
set_option maxHeartbeats 2000000

/-- Join the completed vector prefix and scalar suffix. Setup and transition
must preserve memory and establish the next phase's initial contract. -/
theorem row_outputs (g t : Nat) (l r lv rv ls rs lf rf : Arm64.State)
    (hv : PhaseResult vBase vBase vCount vCount 12 4 0x10628 0x106e8 g l r lv rv)
    (ht : PhaseResult sBase sBase sCount64 sCount32 3 1 0x10684 0x10734 t ls rs lf rf)
    (hmL : ls.mem = lv.mem) (hmR : rs.mem = rv.mem)
    (hbL : sBase ls = vBase l + BitVec.ofNat 64 (48*g))
    (hbR : sBase rs = vBase r + BitVec.ofNat 64 (48*g))
    (hsize : 48*g+12*t < 2^64) :
    ∀ j < 12*g+3*t, Near (lf.mem.read32 (vBase l+BitVec.ofNat 64 (4*j)))
      (rf.mem.read32 (vBase r+BitVec.ofNat 64 (4*j))) := by
  intro j hj
  by_cases h : j < 12*g
  · have outside (base : BitVec 64) (i : Nat) (hi : i < 4) :
        12*t ≤ (base + BitVec.ofNat 64 (4*j) + BitVec.ofNat 64 i -
          (base + BitVec.ofNat 64 (48*g))).toNat := by
      have he : base + BitVec.ofNat 64 (4*j) + BitVec.ofNat 64 i -
          (base + BitVec.ofNat 64 (48*g)) = BitVec.ofNat 64 (4*j+i) - BitVec.ofNat 64 (48*g) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 4*j+i < 2^64 by omega), Nat.mod_eq_of_lt (show 48*g < 2^64 by omega)]
      omega
    have hl : lf.mem.read32 (vBase l+BitVec.ofNat 64 (4*j)) = lv.mem.read32 (vBase l+BitVec.ofNat 64 (4*j)) := by
      rw [← hmL]
      apply read32_preserved
      intro i hi
      apply ht.otherL
      rw [hbL]
      exact outside _ i hi
    have hr : rf.mem.read32 (vBase r+BitVec.ofNat 64 (4*j)) = rv.mem.read32 (vBase r+BitVec.ofNat 64 (4*j)) := by
      rw [← hmR]
      apply read32_preserved
      intro i hi
      apply ht.otherR
      rw [hbR]
      exact outside _ i hi
    rw [hl,hr]
    exact hv.outputs j h
  · have he : 4*j = 48*g+4*(j-12*g) := by omega
    have hl : vBase l+BitVec.ofNat 64 (4*j) = sBase ls+BitVec.ofNat 64 (4*(j-12*g)) := by
      rw [hbL, he, BitVec.ofNat_add, BitVec.add_assoc]
    have hr : vBase r+BitVec.ofNat 64 (4*j) = sBase rs+BitVec.ofNat 64 (4*(j-12*g)) := by
      rw [hbR, he, BitVec.ofNat_add, BitVec.add_assoc]
    rw [hl,hr]
    exact ht.outputs _ (by omega)

/-- Composition of exact memory framing across the vector prefix and scalar suffix. -/
theorem row_outside (g t : Nat) (l r lv rv ls rs lf rf : Arm64.State)
    (hv : PhaseResult vBase vBase vCount vCount 12 4 0x10628 0x106e8 g l r lv rv)
    (ht : PhaseResult sBase sBase sCount64 sCount32 3 1 0x10684 0x10734 t ls rs lf rf)
    (hmL : ls.mem = lv.mem) (hmR : rs.mem = rv.mem)
    (hbL : sBase ls = vBase l + BitVec.ofNat 64 (48*g))
    (hbR : sBase rs = vBase r + BitVec.ofNat 64 (48*g))
    (hsize : 48*g+12*t < 2^64) :
    (∀ p, 48*g+12*t ≤ (p-vBase l).toNat → lf.mem.read8 p = l.mem.read8 p) ∧
    (∀ p, 48*g+12*t ≤ (p-vBase r).toNat → rf.mem.read8 p = r.mem.read8 p) := by
  have outside (base p : BitVec 64) (h : 48*g+12*t ≤ (p-base).toNat) :
      12*t ≤ (p-(base+BitVec.ofNat 64 (48*g))).toNat := by
    have he : p-(base+BitVec.ofNat 64 (48*g)) = (p-base)-BitVec.ofNat 64 (48*g) := by bv_omega
    rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 48*g < 2^64 by omega)]
    have H := (p-base).isLt
    omega
  constructor
  · intro p hp
    have H := ht.otherL p (by rw [hbL]; exact outside _ _ hp)
    rw [hmL] at H
    exact H.trans (hv.otherL p (by omega))
  · intro p hp
    have H := ht.otherR p (by rw [hbR]; exact outside _ _ hp)
    rw [hmR] at H
    exact H.trans (hv.otherR p (by omega))

/-- A row consists of count/4 vector groups and count%4 scalar pixels.
The setup states are explicit, and the final memory covers exactly 3*count words. -/
theorem row_phases (count : Nat) (l r : Arm64.State) (outL outR : BitVec 64)
    (setupL setupR : Arm64.State → Arm64.State)
    (hn : count < 2^31)
    (hbaseL : 0<count/4 → vBase l = outL)
    (hbaseR : 0<count/4 → vBase r = outR)
    (hvl : 0<count/4 → vCount l = BitVec.ofNat 64 (4*(count/4)))
    (hvr : 0<count/4 → vCount r = BitVec.ofNat 64 (4*(count/4)))
    (hpl : 0<count/4 → l.pc = 0x105cc#64)
    (hpr : 0<count/4 → r.pc = 0x106c4#64)
    (hv : Admitted vectorLeft vectorRight VectorContract (count/4) l r)
    (hml : (setupL (runN vectorLeft (count/4) l)).mem = (runN vectorLeft (count/4) l).mem)
    (hmr : (setupR (runN vectorRight (count/4) r)).mem = (runN vectorRight (count/4) r).mem)
    (hbl : 0<count%4 → sBase (setupL (runN vectorLeft (count/4) l)) = outL + BitVec.ofNat 64 (48*(count/4)))
    (hbr : 0<count%4 → sBase (setupR (runN vectorRight (count/4) r)) = outR + BitVec.ofNat 64 (48*(count/4)))
    (hsl : 0<count%4 → sCount64 (setupL (runN vectorLeft (count/4) l)) = BitVec.ofNat 64 (count%4))
    (hsr : 0<count%4 → sCount32 (setupR (runN vectorRight (count/4) r)) = BitVec.ofNat 64 (count%4))
    (hpsl : 0<count%4 → (setupL (runN vectorLeft (count/4) l)).pc = 0x1064c#64)
    (hpsr : 0<count%4 → (setupR (runN vectorRight (count/4) r)).pc = 0x1070c#64)
    (hs : Admitted scalarLeft scalarRight ScalarContract (count%4)
      (setupL (runN vectorLeft (count/4) l)) (setupR (runN vectorRight (count/4) r))) :
    ∀ j < 3*count, Near
      ((runN scalarLeft (count%4) (setupL (runN vectorLeft (count/4) l))).mem.read32
        (outL+BitVec.ofNat 64 (4*j)))
      ((runN scalarRight (count%4) (setupR (runN vectorRight (count/4) r))).mem.read32
        (outR+BitVec.ofNat 64 (4*j))) := by
  intro j hj
  by_cases hg : count/4 = 0
  · have ht : 0<count%4 := by omega
    have S := scalar_phase_equiv (count%4) _ _ (by omega) (by omega) (hsl ht) (hsr ht) hpsl hpsr hs
    have H := S.outputs j (by omega)
    rw [hbl ht,hbr ht] at H
    simpa [hg] using H
  · have hgp : 0<count/4 := by omega
    rw [← hbaseL hgp, ← hbaseR hgp]
    have V := vector_phase_equiv (count/4) l r (by omega) (by omega) (hvl hgp) (hvr hgp) hpl hpr hv
    by_cases h : count%4 = 0
    · simp only [h, runN]
      rw [hml, hmr]
      exact V.outputs j (by omega)
    · have ht : 0<count%4 := by omega
      have S := scalar_phase_equiv (count%4) _ _ (by omega) (by omega) (hsl ht) (hsr ht) hpsl hpsr hs
      exact row_outputs _ _ _ _ _ _ _ _ _ _ V S hml hmr ((hbl ht).trans (by rw [hbaseL hgp])) ((hbr ht).trans (by rw [hbaseR hgp])) (by omega) j (by omega)

/-- The row composition with the measured tail transition, including the branch
that skips a zero remainder. Entry states and per-head contracts are explicit. -/
theorem decoded_row_phases (count : Nat) (l r : Arm64.State) (outL outR : BitVec 64)
    (hn : count < 2^31)
    (hbaseL : 0<count/4 → vBase l = outL)
    (hbaseR : 0<count/4 → vBase r = outR)
    (hvl : 0<count/4 → vCount l = BitVec.ofNat 64 (4*(count/4)))
    (hvr : 0<count/4 → vCount r = BitVec.ofNat 64 (4*(count/4)))
    (hpl : 0<count/4 → l.pc = 0x105cc#64)
    (hpr : 0<count/4 → r.pc = 0x106c4#64)
    (hv : Admitted vectorLeft vectorRight VectorContract (count/4) l r)
    (hbl : 0<count%4 → sBase (rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l)) = outL + BitVec.ofNat 64 (48*(count/4)))
    (hbr : 0<count%4 → sBase (rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r)) = outR + BitVec.ofNat 64 (48*(count/4)))
    (hsl : 0<count%4 → sCount64 (rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l)) = BitVec.ofNat 64 (count%4))
    (hsr : 0<count%4 → sCount32 (rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r)) = BitVec.ofNat 64 (count%4))
    (hpsl : 0<count%4 → (rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l)).pc = 0x1064c#64)
    (hpsr : 0<count%4 → (rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r)).pc = 0x1070c#64)
    (hs : Admitted scalarLeft scalarRight ScalarContract (count%4)
      (rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l)) (rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r))) :
    ∀ j < 3*count, Near
      ((runN scalarLeft (count%4) (rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l))).mem.read32
        (outL+BitVec.ofNat 64 (4*j)))
      ((runN scalarRight (count%4) (rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r))).mem.read32
        (outR+BitVec.ofNat 64 (4*j))) := by
  exact row_phases count l r outL outR (rowTransition64 (count/4) (count%4))
    (rowTransition32 (count/4) (count%4)) hn hbaseL hbaseR hvl hvr hpl hpr hv
    (transition64_mem _ _ _) (transition32_mem _ _ _) hbl hbr hsl hsr hpsl hpsr hs

/-- Evaluation of the measured row up to the RET instruction. Branch choices
are justified by the positive-count entry and transition contracts. -/
def rowRun64 (count : Nat) (s : Arm64.State) : Arm64.State :=
  if count=0 then execWords (row64Words.take 2) s else
    runN scalarLeft (count%4) (rowTransition64 (count/4) (count%4)
      (runN vectorLeft (count/4) (rowEntry64 (count/4) s)))

def rowRun32 (count : Nat) (s : Arm64.State) : Arm64.State :=
  if count=0 then execWords (row32Words.take 2) s else
    runN scalarRight (count%4) (rowTransition32 (count/4) (count%4)
      (runN vectorRight (count/4) (rowEntry32 (count/4) s)))

/-- All coordinates of the decoded row execution at the two ABI output bases.
The remaining obligations are the phase-head range/permission invariant and
settled entry/transition pointers and counters, stated as hypotheses. -/
theorem decoded_row (count : Nat) (a b : Arm64.State)
    (l : Arm64.State) (r : Arm64.State)
    (hl : l = rowEntry64 (count/4) a) (hr : r = rowEntry32 (count/4) b)
    (hn : count < 2^31)
    (hbaseL : 0<count/4 → vBase l = a.regs.read 2)
    (hbaseR : 0<count/4 → vBase r = b.regs.read 2)
    (hvl : 0<count/4 → vCount l = BitVec.ofNat 64 (4*(count/4)))
    (hvr : 0<count/4 → vCount r = BitVec.ofNat 64 (4*(count/4)))
    (hpl : 0<count/4 → l.pc = 0x105cc#64)
    (hpr : 0<count/4 → r.pc = 0x106c4#64)
    (hv : Admitted vectorLeft vectorRight VectorContract (count/4) l r)
    (ls rs : Arm64.State)
    (hls : ls = rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l))
    (hrs : rs = rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r))
    (hbl : 0<count%4 → sBase ls = a.regs.read 2 + BitVec.ofNat 64 (48*(count/4)))
    (hbr : 0<count%4 → sBase rs = b.regs.read 2 + BitVec.ofNat 64 (48*(count/4)))
    (hsl : 0<count%4 → sCount64 ls = BitVec.ofNat 64 (count%4))
    (hsr : 0<count%4 → sCount32 rs = BitVec.ofNat 64 (count%4))
    (hpsl : 0<count%4 → ls.pc = 0x1064c#64)
    (hpsr : 0<count%4 → rs.pc = 0x1070c#64)
    (hs : Admitted scalarLeft scalarRight ScalarContract (count%4) ls rs) :
    ∀ j < 3*count, Near ((rowRun64 count a).mem.read32 (a.regs.read 2+BitVec.ofNat 64 (4*j)))
      ((rowRun32 count b).mem.read32 (b.regs.read 2+BitVec.ofNat 64 (4*j))) := by
  intro j hj
  have hc : count ≠ 0 := by omega
  subst ls; subst rs
  have H := decoded_row_phases count l r _ _ hn hbaseL hbaseR hvl hvr hpl hpr hv hbl hbr hsl hsr hpsl hpsr hs j hj
  rw [hl,hr] at H
  simpa [rowRun64,rowRun32,hc] using H

/-- Final scalar phase exits at the RET instruction if the tail is nonempty.
If it is empty, the decoded post-vector comparison takes the RET edge when
its preserved count registers agree. -/
theorem decoded_row_exit (count : Nat) (a b : Arm64.State)
    (l r : Arm64.State) (hl : l = rowEntry64 (count/4) a) (hr : r = rowEntry32 (count/4) b)
    (hn : 0<count) (hsize : count < 2^31)
    (hvl : 0<count/4 → vCount l = BitVec.ofNat 64 (4*(count/4)))
    (hvr : 0<count/4 → vCount r = BitVec.ofNat 64 (4*(count/4)))
    (hpl : 0<count/4 → l.pc = 0x105cc#64) (hpr : 0<count/4 → r.pc = 0x106c4#64)
    (hv : Admitted vectorLeft vectorRight VectorContract (count/4) l r)
    (ls rs : Arm64.State)
    (hls : ls = rowTransition64 (count/4) (count%4) (runN vectorLeft (count/4) l))
    (hrs : rs = rowTransition32 (count/4) (count%4) (runN vectorRight (count/4) r))
    (hsl : 0<count%4 → sCount64 ls = BitVec.ofNat 64 (count%4))
    (hsr : 0<count%4 → sCount32 rs = BitVec.ofNat 64 (count%4))
    (hpsl : 0<count%4 → ls.pc = 0x1064c#64) (hpsr : 0<count%4 → rs.pc = 0x1070c#64)
    (hs : Admitted scalarLeft scalarRight ScalarContract (count%4) ls rs)
    (heL : count%4=0 → (runN vectorLeft (count/4) l).regs.read 9 = (runN vectorLeft (count/4) l).regs.read 8)
    (heR : count%4=0 → (runN vectorRight (count/4) r).regs.read 8 = (runN vectorRight (count/4) r).regs.read 9) :
    (rowRun64 count a).pc = 0x10684#64 ∧ (rowRun32 count b).pc = 0x10734#64 := by
  have hc : count ≠ 0 := by omega
  by_cases ht : count%4=0
  · have hg : 0<count/4 := by omega
    have V := vector_phase_equiv (count/4) l r (by omega) (by omega) (hvl hg) (hvr hg) hpl hpr hv
    have hpL := V.pcL
    have hpR := V.pcR
    rw [ite_eq_right (show count/4 ≠ 0 by omega)] at hpL hpR
    have L := (vector_exit64 (runN vectorLeft (count/4) l)).1
    have R := (vector_exit32 (runN vectorRight (count/4) r)).1
    rw [ite_eq_left (heL ht), hpL] at L
    rw [ite_eq_left (heR ht), hpR] at R
    unfold rowRun64 rowRun32
    simp only [hc, ite_false, ← hl, ← hr, ht, runN, rowTransition64, rowTransition32,
      show count/4 ≠ 0 by omega, ite_true]
    exact ⟨L,R⟩
  · have hp : 0<count%4 := by omega
    have S := scalar_phase_equiv (count%4) ls rs (by omega) (by omega) (hsl hp) (hsr hp) hpsl hpsr hs
    have L := S.pcL
    have R := S.pcR
    rw [ite_eq_right ht] at L R
    unfold rowRun64 rowRun32
    simp only [hc, ite_false, ← hl, ← hr, ← hls, ← hrs]
    exact ⟨L,R⟩

#print axioms decoded_row
#print axioms decoded_row_exit
#print axioms decoded_row_phases
#print axioms row_phases
#print axioms row_outputs
#print axioms vector_phase_equiv
#print axioms scalar_phase_equiv
end StereoApprox.Row
