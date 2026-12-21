import CanonicalVectorRun

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Join exact phase summaries of contiguous output ranges, with arbitrary
memory-preserving setup between them. The final row has one reference word
sequence, and no earlier word can be overwritten by the suffix. -/
theorem exact_phase_join (vbase sbase : Arm64.State → BitVec 64) (vw sw g n : Nat)
    (ref : Nat → BitVec 32) (a b c d : Arm64.State)
    (hV : ExactPhase vbase vw g ref a b)
    (hS : ExactPhase sbase sw n (fun j => ref (vw*g+j)) c d)
    (hm : c.mem = b.mem) (hb : sbase c = vbase a+BitVec.ofNat 64 (4*vw*g))
    (hsize : 4*vw*g+4*sw*n < 2^64) :
    (∀ j < vw*g+sw*n, d.mem.read32 (vbase a+BitVec.ofNat 64 (4*j)) = ref j) ∧
      (∀ p, 4*vw*g+4*sw*n ≤ (p-vbase a).toNat → d.mem.read8 p = a.mem.read8 p) := by
  simp only [Nat.mul_assoc] at hsize hb ⊢
  constructor
  · intro j hj
    by_cases hfirst : j < vw*g
    · have H : d.mem.read32 (vbase a+BitVec.ofNat 64 (4*j)) = b.mem.read32 (vbase a+BitVec.ofNat 64 (4*j)) := by
        rw [← hm]
        apply read32_preserved
        intro i hi
        apply hS.other
        rw [Nat.mul_assoc,hb,add_offsets]
        have he : vbase a+BitVec.ofNat 64 (4*j+i)-(vbase a+BitVec.ofNat 64 (4*(vw*g))) =
          BitVec.ofNat 64 (4*j+i)-BitVec.ofNat 64 (4*(vw*g)) := by bv_omega
        rw [he,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show 4*j+i<2^64 by omega),Nat.mod_eq_of_lt (show 4*(vw*g)<2^64 by omega)]
        omega
      exact H.trans (hV.outputs j hfirst)
    · have hrem : j-vw*g<sw*n := by omega
      have he : 4*j=4*(vw*g)+4*(j-vw*g) := by omega
      have H : vbase a+BitVec.ofNat 64 (4*j) = sbase c+BitVec.ofNat 64 (4*(j-vw*g)) := by rw [hb,add_offsets,← he]
      rw [H,hS.outputs _ hrem]
      congr 1; omega
  · intro p hp
    have he : p-(vbase a+BitVec.ofNat 64 (4*(vw*g))) = (p-vbase a)-BitVec.ofNat 64 (4*(vw*g)) := by bv_omega
    have hout : 4*(sw*n) ≤ (p-sbase c).toNat := by
      rw [hb,he,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4*(vw*g) < 2^64 by omega)]
      have H := (p-vbase a).isLt
      omega
    have H := hS.other p (by simpa [Nat.mul_assoc] using hout)
    rw [hm] at H
    exact H.trans (hV.other p (by rw [Nat.mul_assoc]; omega))

/-- The reference row is composed from its actual two-pixel loop and scalar
remainder when the measured dispatch supplies the stated phase heads. -/
theorem standard_row_phase (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (a c : Arm64.State)
    (hsize : 2*g+n=width.val)
    (hv : StandardVectorAdmitted width height y m src 0 g a)
    (hs : StandardScalarAdmitted width height y m src (2*g) n c)
    (hm : c.mem = (runN standardVectorStep g a).mem)
    (hb : scalarOutBase c = standardVectorBase a+BitVec.ofNat 64 (24*g)) :
    let f := runN standardScalarStep n c
    (∀ j < 3*width.val, f.mem.read32 (standardVectorBase a+BitVec.ofNat 64 (4*j)) = rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val ≤ (p-standardVectorBase a).toNat → f.mem.read8 p = a.mem.read8 p) := by
  have V := standard_vector_phase width height y m src 0 g a (by omega) hv
  have S := standard_scalar_phase width height y m src (2*g) n c (by omega) hs
  have hr : rowWord width height y m src (2*g) = fun j => rowWord width height y m src 0 (6*g+j) := by
    funext j
    unfold rowWord
    rw [show 2*g+j/3 = 0+(6*g+j)/3 by omega,show (6*g+j)%3=j%3 by omega]
  rw [hr] at S
  have H := exact_phase_join standardVectorBase scalarOutBase 6 3 g n _ _ _ _ _ V S hm hb (by have := width.isLt; omega)
  exact ⟨fun j hj => H.1 j (by omega),fun p hp => H.2 p (by omega)⟩

/-- Reference mixed row composition with the measured transition itself,
deriving both memory and output adjacency from the vector entry. -/
theorem standard_mixed_row_phase (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : Arm64.State)
    (hg : 0<g) (hn : 0<n) (hs : 2*g+n=width.val)
    (h : StandardVectorSuffix width height y m src 0 g s)
    (hbase : s.regs.read 27=standardVectorBase s)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (hr : s.mem.canRead (s.sp+96#64) 8=true)
    (hc : s.mem.read64 (s.sp+96#64)=BitVec.ofNat 64 (2*g))
    (sep : ∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-standardVectorBase s).toNat)
    (Q : ScalarTailConstants s width height y m)
    (M : ScalarTailMemory s src g n) :
    let c := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1)
      (runN standardVectorStep g s)
    let f := runN standardScalarStep n c
    (∀ j<3*width.val, f.mem.read32 (standardVectorBase s+BitVec.ofNat 64 (4*j)) =
      rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-standardVectorBase s).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x15826c#64 := by
  let c := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1)
      (runN standardVectorStep g s)
  have D := standard_vector_scalar_dispatch width height y m src g n s hg hn hs h hbase hwidth hr hc sep
  have V := standard_vector_suffix_admitted width height y m src 0 g s (by omega) h
  have tail := standard_vector_scalar_suffix width height y m src g n s hg hn hs h hbase hwidth hr hc sep Q M
  have S := standard_scalar_suffix_admitted width height y m src (2*g) n c hs tail
  have F := standard_row_phase width height y m src g n s c hs V S D.2.1 D.2.2.2
  exact ⟨F.1,F.2,standard_scalar_phase_exit width height y m src (2*g) n c hn hs S⟩

/-- Reference scalar-only dispatch starts at the measured zero-index setup.
The scalar phase contract is instantiated at its actual successor state. -/
theorem standard_scalar_only_row (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State)
    (hw : 0<width.val) (pc : s.pc=0x1581a8#64)
    (tail : StandardScalarSuffix width height y m src 0 width.val
      (execWords standardScalarEntryWords s)) :
    let c := execWords standardScalarEntryWords s
    let f := runN standardScalarStep width.val c
    c.pc=0x1581c0#64 ∧
    (∀ j<3*width.val, f.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j)) =
      rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x15826c#64 := by
  let c := execWords standardScalarEntryWords s
  have D := standard_short_setup s
  have B : scalarOutBase c=s.regs.read 27 := by
    unfold scalarOutBase
    rw [D.2.1]
    bv_omega
  have S := standard_scalar_suffix_admitted width height y m src 0 width.val c (by omega) tail
  have F := standard_scalar_phase width height y m src 0 width.val c (by omega) S
  dsimp only
  refine ⟨?_,?_,?_,standard_scalar_phase_exit width height y m src 0 width.val c hw (by omega) S⟩
  · rw [D.2.2.2,pc]; decide
  · intro j hj
    rw [←B]
    exact F.outputs j (by omega)
  · intro p hp
    rw [←B] at hp
    exact (F.other p (by omega)).trans (congrArg (fun mem => mem.read8 p) D.2.2.1)

end StereoApprox.Canonical
