import CanonicalReferenceVectorSetup
import CanonicalReferenceInit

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
    (M : ScalarTailMemory s src g n (standardVectorBase s)) :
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

/-- Derive the scalar-only suffix from the state at the measured zero-index
setup, using the initial converted source and output access contracts. -/
private theorem standard_scalar_only_suffix_cut (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s c : Arm64.State)
    (hw : 0<width.val) (pc : s.pc=0x1581a8#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m) (one : s.readVReg64 9=0x3ff0000000000000)
    (M : ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (D : c.regs.read 10=0 ∧ c.regs.read 11=s.regs.read 27+4#64 ∧ c.mem=s.mem ∧ c.pc=s.pc+24#64)
    (F : (∀ r : BitVec 5, r≠10 → r≠11 → c.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, c.readVReg64 r=s.readVReg64 r)) :
    StandardScalarSuffix width height y m src 0 width.val c := by
  have B : scalarOutBase c=s.regs.read 27 := by
    unfold scalarOutBase
    rw [D.2.1]
    bv_omega
  have A : scalarInputAddr c=s.regs.read 9 := by
    unfold scalarInputAddr
    rw [F.1 9 (by decide) (by decide),D.1]
    simp
  have V (j : Nat) (hj : j<width.val) :
      c.mem.read32 (scalarInputAddr c+BitVec.ofNat 64 (4*j))=
        disparity32 (BitVec.ofNat 16 (src (0+j)).val) := by
    rw [A,D.2.2.1]
    simpa only [Nat.mul_zero,Nat.zero_add] using M.source j hj
  have R (j : Nat) (hj : j<width.val) : c.mem.canRead (scalarInputAddr c+BitVec.ofNat 64 (4*j)) 4=true := by
    rw [A,D.2.2.1]
    simpa only [Nat.mul_zero,Nat.zero_add] using M.reads j hj
  have W (j : Nat) (hj : j<width.val) (k : Nat) (hk : k<3) :
      c.mem.canWrite (scalarOutBase c+BitVec.ofNat 64 (12*j+4*k)) 4=true := by
    rw [B,D.2.2.1]
    simpa only [Nat.mul_zero,Nat.zero_add] using M.writes j hj k hk
  refine ⟨?_,?_,(F.1 28 (by decide) (by decide)).trans hwidth,V,R,W,?_⟩
  · intro hx
    have outY : scalarOutBase c+4#64=c.regs.read 11 := by unfold scalarOutBase; bv_omega
    have outZ : scalarOutBase c+8#64=c.regs.read 11+4#64 := by unfold scalarOutBase; bv_omega
    constructor
    · simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using R 0 hw
    · simpa only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using V 0 hw
    · exact D.1
    · rw [F.2 0]; exact Q.y
    · rw [F.2 8]; exact Q.q0
    · rw [F.2 9]; exact one
    · rw [F.2 1]; exact Q.q00
    · rw [F.2 2]; exact Q.q01
    · rw [F.2 3]; exact Q.q02
    · rw [F.2 4]; exact Q.q03
    · rw [F.2 5]; exact Q.q10
    · rw [F.2 6]; exact Q.q11
    · rw [F.2 7]; exact Q.q12
    · rw [F.2 16]; exact Q.q13
    · rw [F.2 17]; exact Q.q20
    · rw [F.2 18]; exact Q.q21
    · rw [F.2 19]; exact Q.q22
    · rw [F.2 20]; exact Q.q23
    · rw [F.2 21]; exact Q.q30
    · rw [F.2 22]; exact Q.q31
    · rw [F.2 23]; exact Q.q32
    · rw [F.2 24]; exact Q.q33
    · rw [F.2 25]; exact Q.minimum
    · rw [F.1 16 (by decide) (by decide)]; exact Q.epsilon
    · rw [F.1 17 (by decide) (by decide)]; exact Q.bigZ
    · simpa only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using W 0 hw 0 (by decide)
    · rw [←outY]; exact W 0 hw 1 (by decide)
    · rw [←outZ]; exact W 0 hw 2 (by decide)
  · rw [D.2.2.2,pc]; decide
  · intro j hj k hk i hi
    rw [A,B]
    simpa only [Nat.mul_zero,Nat.zero_add] using M.scalarSeparate j hj k hk i hi

theorem standard_scalar_only_suffix (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State)
    (hw : 0<width.val) (pc : s.pc=0x1581a8#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m) (one : s.readVReg64 9=0x3ff0000000000000)
    (M : ScalarTailMemory s src 0 width.val (s.regs.read 27)) :
    StandardScalarSuffix width height y m src 0 width.val (execWords standardScalarEntryWords s) := by
  exact standard_scalar_only_suffix_cut width height y m src s (execWords standardScalarEntryWords s)
    hw pc hwidth Q one M (standard_short_setup s) (standard_short_setup_frame s)

/-- Reference scalar-only dispatch starts at the measured zero-index setup.
The scalar phase contract is instantiated at its actual successor state. -/
theorem standard_scalar_only_row (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State)
    (hw : 0<width.val) (pc : s.pc=0x1581a8#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m) (one : s.readVReg64 9=0x3ff0000000000000)
    (M : ScalarTailMemory s src 0 width.val (s.regs.read 27)) :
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
  have tail := standard_scalar_only_suffix width height y m src s hw pc hwidth Q one M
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

/-- The actual vector-only row from PC 0x15835c, including its three stack
stores, counted projection, and final width-equality branch. -/
theorem standard_vector_only_from_setup (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g : Nat) (s : Arm64.State)
    (hg : 0<g) (hs : 2*g=width.val) (pc : s.pc=0x15835c#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m)
    (M : ReferenceVectorEntryMemory s src g)
    (sep : ∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat) :
    let a := execWords standardVectorEntryWords s
    let b := runN standardVectorStep g a
    let f := execWords (standardVectorExitWords.take 4) b
    (∀ j<3*width.val, f.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j)) =
      rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x15826c#64 := by
  have E := reference_vector_entry_effect s M.stackAligned (M.scratchWrite 160 (by decide))
    (M.scratchWrite 176 (by decide)) (M.scratchWrite 144 (by decide)) M.countRead M.indexRead
  have H := reference_vector_entry_suffix s width height y m src g pc Q M
  let a := execWords standardVectorEntryWords s
  have EA : a=referenceVectorEntryModel s := E
  have F := reference_vector_entry_frame s
  obtain ⟨r10,r11,r12,v12,v29,v30,v31,memFrame,spFrame,PC,status,regs,simd⟩ := F
  have base : standardVectorBase a=s.regs.read 27 := by unfold standardVectorBase; rw [EA]; exact r11
  have sp : a.sp=s.sp := by rw [EA]; exact spFrame
  have mem : a.mem=referenceVectorStack s := by rw [EA]; exact memFrame
  have widthReg : a.regs.read 28=BitVec.ofNat 64 width.val := by
    rw [EA,regs 28 (by decide) (by decide) (by decide),hwidth]
  have R : a.mem.canRead (a.sp+96#64) 8=true := by
    rw [sp,mem]
    exact reference_mem_read_mono (reference_vector_stack_mono s) _ _ M.countRead
  have count : a.mem.read64 (a.sp+96#64)=BitVec.ofNat 64 (2*g) := by
    rw [sp,mem]
    exact (reference_vector_stack_count s).trans M.count
  have S := standard_vector_only_row width height y m src g a hg hs H widthReg R count
    (by rw [sp,base]; exact sep)
  dsimp only
  refine ⟨?_,?_,S.2.2⟩
  · intro j hj; rw [←base]; exact S.1 j hj
  · intro p hp hscratch
    exact (S.2.1 p (by rw [base]; exact hp)).trans (by rw [mem]; exact reference_vector_stack_other s p hscratch)

/-- The actual mixed reference row from the measured vector setup PC.
All projection and scalar-tail contracts are derived from this initial state. -/
theorem standard_mixed_from_setup (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : Arm64.State)
    (hg : 0<g) (hn : 0<n) (hs : 2*g+n=width.val) (pc : s.pc=0x15835c#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m)
    (M : ReferenceVectorEntryMemory s src g)
    (tail : ScalarTailMemory s src g n (s.regs.read 27))
    (sep : ∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat)
    (tailScratch : ∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
      BitVec.ofNat 64 i-(s.sp+144#64)).toNat) :
    let a := execWords standardVectorEntryWords s
    let b := runN standardVectorStep g a
    let c := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) b
    let f := runN standardScalarStep n c
    (∀ j<3*width.val, f.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j)) =
      rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x15826c#64 := by
  have E := reference_vector_entry_effect s M.stackAligned (M.scratchWrite 160 (by decide))
    (M.scratchWrite 176 (by decide)) (M.scratchWrite 144 (by decide)) M.countRead M.indexRead
  have H := reference_vector_entry_suffix s width height y m src g pc Q M
  let a := execWords standardVectorEntryWords s
  have EA : a=referenceVectorEntryModel s := E
  have F := reference_vector_entry_frame s
  obtain ⟨r10,r11,r12,v12,v29,v30,v31,memFrame,spFrame,PC,status,regs,simd⟩ := F
  have base : standardVectorBase a=s.regs.read 27 := by unfold standardVectorBase; rw [EA]; exact r11
  have baseReg : a.regs.read 27=standardVectorBase a := by rw [base,EA]; exact regs 27 (by decide) (by decide) (by decide)
  have sp : a.sp=s.sp := by rw [EA]; exact spFrame
  have mem : a.mem=referenceVectorStack s := by rw [EA]; exact memFrame
  have widthReg : a.regs.read 28=BitVec.ofNat 64 width.val := by
    rw [EA,regs 28 (by decide) (by decide) (by decide),hwidth]
  have R : a.mem.canRead (a.sp+96#64) 8=true := by
    rw [sp,mem]
    exact reference_mem_read_mono (reference_vector_stack_mono s) _ _ M.countRead
  have count : a.mem.read64 (a.sp+96#64)=BitVec.ofNat 64 (2*g) := by
    rw [sp,mem]
    exact (reference_vector_stack_count s).trans M.count
  have T := reference_vector_entry_tail s width height y m src g n Q M tail tailScratch
  have S := standard_mixed_row_phase width height y m src g n a hg hn hs H baseReg widthReg R count
    (by rw [sp,base]; exact sep) T.1 T.2
  dsimp only
  refine ⟨?_,?_,S.2.2⟩
  · intro j hj; rw [←base]; exact S.1 j hj
  · intro p hp hscratch
    exact (S.2.1 p (by rw [base]; exact hp)).trans (by rw [mem]; exact reference_vector_stack_other s p hscratch)

/-- Actual decoded reference row after the source conversion, including
the measured constant loads, alias branches and all projection paths. -/
def referenceRowRun (s : Arm64.State) (width g n : Nat) : Arm64.State :=
  let a := referenceRowDispatch s
  if a.pc=0x1581a8#64 then runN standardScalarStep width (execWords standardScalarEntryWords a)
  else
    let b := runN standardVectorStep g (execWords standardVectorEntryWords a)
    if n=0 then execWords (standardVectorExitWords.take 4) b
    else runN standardScalarStep n (execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) b)

/-- The measured vector branch condition at the original reference row
constant-load entry. -/
abbrev referenceUsesVector (s : Arm64.State) : Prop :=
  (s.regs.read 26).truncate 32≠1#32 ∧
  (s.regs.read 9+s.mem.read64 (s.sp+104#64)≤s.regs.read 27 ∨
   s.regs.read 27+s.mem.read64 (s.sp+88#64)≤s.regs.read 9)

/-- Complete reference projection row from one post-conversion caller state.
The byte frame excludes the reference stack broadcast scratch interval. -/
theorem reference_row_from_dispatch (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : Arm64.State)
    (hw : 0<width.val) (hs : 2*g+n=width.val) (pc : s.pc=0x158158#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (C : ReferenceRowConstants s width height y m)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true)
    (scalar : ¬referenceUsesVector s → ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (vector : referenceUsesVector s → 0<g ∧ ReferenceVectorEntryMemory s src g ∧
      ScalarTailMemory s src g n (s.regs.read 27) ∧
      (∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat) ∧
      (∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(s.sp+144#64)).toNat)) :
    let f := referenceRowRun s width.val g n
    (∀ j<3*width.val, f.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j)) =
      rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x15826c#64 := by
  let a := referenceRowDispatch s
  have D := reference_row_dispatch s width height y m pc C hr1 hr2
  obtain ⟨Q,one,mem,sp,regs,P⟩ := D
  have source : a.regs.read 9=s.regs.read 9 := regs 9 (by decide)
  have base : a.regs.read 27=s.regs.read 27 := regs 27 (by decide)
  have widthReg : a.regs.read 28=BitVec.ofNat 64 width.val := (regs 28 (by decide)).trans hwidth
  change a.pc=(if referenceUsesVector s then 0x15835c#64 else 0x1581a8#64) at P
  by_cases hv : referenceUsesVector s
  · have apc : a.pc=0x15835c#64 := by rw [P,ite_eq_left hv]
    obtain ⟨hg,M,T,sep,tailScratch⟩ := vector hv
    have MA := reference_vector_entry_memory_frame s a src g M mem sp source base
    have TA : ScalarTailMemory a src g n (a.regs.read 27) := by
      rw [base]
      exact reference_scalar_tail_memory_frame s a src g n _ T mem source
    have SA : ∀ i<8, 24*g≤(a.sp+96#64+BitVec.ofNat 64 i-a.regs.read 27).toNat := by rw [sp,base]; exact sep
    have TS : ∀ j<n, ∀ i<4, 48≤(a.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(a.sp+144#64)).toNat := by rw [source,sp]; exact tailScratch
    have ne : a.pc≠0x1581a8#64 := by rw [apc]; decide
    dsimp only [referenceRowRun]
    rw [ite_eq_right ne]
    by_cases hn : n=0
    · have F := standard_vector_only_from_setup width height y m src g a hg (by omega) apc
        widthReg Q MA SA
      rw [ite_eq_left hn]
      refine ⟨?_,?_,F.2.2⟩
      · intro j hj; rw [←base]; exact F.1 j hj
      · intro p hp hs'; exact (F.2.1 p (by rw [base]; exact hp) (by rw [sp]; exact hs')).trans
          (congrArg (fun m => m.read8 p) mem)
    · have F := standard_mixed_from_setup width height y m src g n a hg (by omega) hs apc
        widthReg Q MA TA SA TS
      rw [ite_eq_right hn]
      refine ⟨?_,?_,F.2.2⟩
      · intro j hj; rw [←base]; exact F.1 j hj
      · intro p hp hs'; exact (F.2.1 p (by rw [base]; exact hp) (by rw [sp]; exact hs')).trans
          (congrArg (fun m => m.read8 p) mem)
  · have apc : a.pc=0x1581a8#64 := by rw [P,ite_eq_right hv]
    have T : ScalarTailMemory a src 0 width.val (a.regs.read 27) := by
      rw [base]
      exact reference_scalar_tail_memory_frame s a src 0 width.val _ (scalar hv) mem source
    have F := standard_scalar_only_row width height y m src a hw apc widthReg Q one T
    dsimp only [referenceRowRun]
    rw [ite_eq_left apc]
    refine ⟨?_,?_,F.2.2.2⟩
    · intro j hj; rw [←base]; exact F.2.1 j hj
    · intro p hp _; exact (F.2.2.1 p (by rw [base]; exact hp)).trans (congrArg (fun m => m.read8 p) mem)

end StereoApprox.Canonical
