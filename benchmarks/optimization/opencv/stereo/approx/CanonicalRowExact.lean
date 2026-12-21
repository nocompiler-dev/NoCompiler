import CanonicalCompose
import CanonicalFastRun
import CanonicalCallerTrace
import CanonicalCallerSuffix

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def FallbackInputsAdmitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) : Nat → Nat → Arm64.State → Prop
  | _, 0, _ => True
  | start, n+1, s => ∃ hx : start < 2592,
      FallbackLoopInputs s width height ⟨start,hx⟩ y (src start) m ∧
      s.regs.read 8 = BitVec.ofNat 64 (n+1) ∧
      FallbackInputsAdmitted width height y m src (start+1) n (fallbackStep s)

theorem fallback_admission_from_pre (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n ≤ width.val)
    (h : FallbackInputsAdmitted width height y m src start n s)
    (pre : ∀ j < 3*n, s.mem.read32 (fallbackOutBase s+BitVec.ofNat 64 (4*j)) =
      fastPreWord width height y m src start j) :
    FallbackAdmitted width height y m src start n s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hx,H,hcount,ht⟩ := h
    have P : FallbackLoopHead s width height ⟨start,hx⟩ y (src start) m := by
      refine ⟨H,?_⟩
      have p0 := pre 0 (by omega)
      have p1 := pre 1 (by omega)
      have p2 := pre 2 (by omega)
      simp only [fastPreWord] at p0 p1 p2
      exact ⟨by change s.mem.read32 (fallbackOutBase s+0#64) = _ at p0; rw [BitVec.add_zero] at p0; exact p0,
        p1,p2⟩
    refine ⟨hx,P,hcount,ih (start+1) (fallbackStep s) (by omega) ht ?_⟩
    let t := fallbackStep s
    have F := (fallback_step s width height ⟨start,hx⟩ y (src start) m P).1
    intro j hj
    change t.mem.read32 (fallbackOutBase t+BitVec.ofNat 64 (4*j)) = _
    have adr : fallbackOutBase t+BitVec.ofNat 64 (4*j) =
        fallbackOutBase s+BitVec.ofNat 64 (4*(j+3)) := by
      rw [F.next,add_offsets]
      congr 2
      omega
    rw [adr]
    have preserved : t.mem.read32 (fallbackOutBase s+BitVec.ofNat 64 (4*(j+3))) =
        s.mem.read32 (fallbackOutBase s+BitVec.ofNat 64 (4*(j+3))) := by
      apply read32_preserved
      intro i hi
      apply F.other
      rw [add_offsets,show fallbackOutBase s+BitVec.ofNat 64 (4*(j+3)+i)-fallbackOutBase s = BitVec.ofNat 64 (4*(j+3)+i) by bv_omega,BitVec.toNat_ofNat]
      have hb := width.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [preserved,pre (j+3) (by omega)]
    unfold fastPreWord
    rw [show start+(j+3)/3=start+1+j/3 by omega,show (j+3)%3=j%3 by omega]

/-- The measured row paths produce equal XYZ words when their reached heads
satisfy the input, output, and control contracts. -/
theorem measured_row_exact (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536)
    (g n : Nat) (a c b : Arm64.State)
    (hy : y.val < height.val)
    (hsize : 2*g+n=width.val)
    (hv : StandardVectorAdmitted width height y m src 0 g a)
    (hs : StandardScalarAdmitted width height y m src (2*g) n c)
    (hm : c.mem = (runN standardVectorStep g a).mem)
    (hb : scalarOutBase c = standardVectorBase a+BitVec.ofNat 64 (24*g))
    (hf : FallbackAdmitted width height y m src 0 width.val b) :
    ∀ j < 3*width.val,
      (runN standardScalarStep n c).mem.read32 (standardVectorBase a+BitVec.ofNat 64 (4*j)) =
      (runN fallbackStep width.val b).mem.read32 (fallbackOutBase b+BitVec.ofNat 64 (4*j)) := by
  have S := standard_row_phase width height y m src g n a c hsize hv hs hm hb
  have F := fallback_phase width height y m src 0 width.val b (by omega) hf
  intro j hj
  rw [S.1 j hj,F.outputs j (by omega)]
  exact final_word_exact width height y m src hy j hj (by have := width.isLt; omega)

/-- Compose both measured projection row paths and the caller fallback.
The pre-existing output of each fallback head follows from the fast kernel
and its outside-byte preservation theorem. -/
theorem measured_row_pipeline_exact (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536)
    (g n u v : Nat) (a c f k b : Arm64.State)
    (hy : y.val < height.val)
    (hsize : 2*g+n=width.val)
    (hv : StandardVectorAdmitted width height y m src 0 g a)
    (hs : StandardScalarAdmitted width height y m src (2*g) n c)
    (hm : c.mem = (runN standardVectorStep g a).mem)
    (hb : scalarOutBase c = standardVectorBase a+BitVec.ofNat 64 (24*g))
    (fsize : 4*u+v=width.val)
    (fv : FastVectorAdmitted width height y src m 0 u f)
    (fs : FastScalarAdmitted width height y src m (4*u) v k)
    (fm : k.mem = (runN vectorLeft u f).mem)
    (fb : sBase k = vBase f+BitVec.ofNat 64 (48*u))
    (bm : b.mem = (runN scalarLeft v k).mem)
    (bb : fallbackOutBase b=vBase f)
    (inputs : FallbackInputsAdmitted width height y m src 0 width.val b) :
    (∀ j < 3*width.val,
      (runN standardScalarStep n c).mem.read32 (standardVectorBase a+BitVec.ofNat 64 (4*j)) =
      (runN fallbackStep width.val b).mem.read32 (vBase f+BitVec.ofNat 64 (4*j))) ∧
    (∀ p, 12*width.val ≤ (p-standardVectorBase a).toNat →
      (runN standardScalarStep n c).mem.read8 p=a.mem.read8 p) ∧
    (∀ p, 12*width.val ≤ (p-vBase f).toNat →
      (runN fallbackStep width.val b).mem.read8 p=f.mem.read8 p) := by
  have F := fast_row_phases width height y src m u v f k fsize fv fs fm fb
  have A := fallback_admission_from_pre width height y m src 0 width.val b (by omega) inputs
    (by intro j hj; rw [bb,bm]; exact F.1 j (by omega))
  refine ⟨?_,(standard_row_phase width height y m src g n a c hsize hv hs hm hb).2,?_⟩
  · intro j hj
    rw [←bb]
    exact measured_row_exact width height y m src g n a c b hy hsize hv hs hm hb A j hj
  · intro p hp
    have E := fallback_phase width height y m src 0 width.val b (by omega) A
    have h : 4*3*width.val ≤ (p-fallbackOutBase b).toNat := by rw [bb]; exact hp
    exact (E.other p h).trans (by rw [bm]; exact F.2 p hp)

/-- Row equivalence with single-entry contracts for each projection and fallback phase. -/
theorem measured_row_pipeline_suffix_exact (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536)
    (g n u v : Nat) (a c f k b : Arm64.State)
    (hy : y.val < height.val)
    (hsize : 2*g+n=width.val)
    (hv : StandardVectorSuffix width height y m src 0 g a)
    (hs : StandardScalarSuffix width height y m src (2*g) n c)
    (hm : c.mem = (runN standardVectorStep g a).mem)
    (hb : scalarOutBase c = standardVectorBase a+BitVec.ofNat 64 (24*g))
    (fsize : 4*u+v=width.val)
    (fv : FastVectorSuffix width height y src m 0 u f)
    (fs : FastScalarSuffix width height y src m (4*u) v k)
    (fm : k.mem = (runN vectorLeft u f).mem)
    (fb : sBase k = vBase f+BitVec.ofNat 64 (48*u))
    (bm : b.mem = (runN scalarLeft v k).mem)
    (bb : fallbackOutBase b=vBase f)
    (inputs : FallbackSuffixInputs width height y m src 0 width.val b) :
    (∀ j < 3*width.val,
      (runN standardScalarStep n c).mem.read32 (standardVectorBase a+BitVec.ofNat 64 (4*j)) =
      (runN fallbackStep width.val b).mem.read32 (vBase f+BitVec.ofNat 64 (4*j))) ∧
    (∀ p, 12*width.val ≤ (p-standardVectorBase a).toNat →
      (runN standardScalarStep n c).mem.read8 p=a.mem.read8 p) ∧
    (∀ p, 12*width.val ≤ (p-vBase f).toNat →
      (runN fallbackStep width.val b).mem.read8 p=f.mem.read8 p) := by
  have HA := standard_vector_suffix_admitted width height y m src 0 g a (by omega) hv
  have HC := standard_scalar_suffix_admitted width height y m src (2*g) n c (by omega) hs
  have F := fast_row_phases width height y src m u v f k fsize
    (fast_vector_suffix_admitted width height y src m 0 u f (by omega) fv)
    (fast_scalar_suffix_admitted width height y src m (4*u) v k (by omega) fs) fm fb
  have H : FallbackSuffix width height y m src 0 width.val b := by
    refine ⟨inputs,?_⟩
    intro j hj l hl
    rw [bb,bm,show 12*j+4*l=4*(3*j+l) by omega,F.1 (3*j+l) (by omega)]
    unfold fastPreWord
    rw [show (3*j+l)/3=j by omega,show (3*j+l)%3=l by omega]
  have A := fallback_suffix_admitted width height y m src 0 width.val b (by omega) H
  refine ⟨?_,(standard_row_phase width height y m src g n a c hsize HA HC hm hb).2,?_⟩
  · intro j hj
    rw [←bb]
    exact measured_row_exact width height y m src g n a c b hy hsize HA HC hm hb A j hj
  · intro p hp
    have E := fallback_phase width height y m src 0 width.val b (by omega) A
    have h : 4*3*width.val ≤ (p-fallbackOutBase b).toNat := by rw [bb]; exact hp
    exact (E.other p h).trans (by rw [bm]; exact F.2 p hp)

#print axioms measured_row_pipeline_exact
#print axioms measured_row_pipeline_suffix_exact

/-- Exact equality of the two measured decoded row pipelines from their
initial caller states: reference post-conversion dispatch and specialized
pre-BLR preparation. All projection and fallback loop heads are derived. -/
theorem measured_caller_row_exact (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536) (g n : Nat) (s t : Arm64.State)
    (hw : 0<width.val) (hy : y.val<height.val) (hs : 2*g+n=width.val)
    (pc : s.pc=0x158158#64) (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (C : ReferenceRowConstants s width height y m)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true)
    (scalar : ¬referenceUsesVector s → ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (vector : referenceUsesVector s → 0<g ∧ ReferenceVectorEntryMemory s src g ∧
      ScalarTailMemory s src g n (s.regs.read 27) ∧
      (∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat) ∧
      (∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(s.sp+144#64)).toNat))
    (K : FastCallerInputs width height y src m t)
    (F : FallbackInitialData width height y m src t) (P : FallbackProtected width t) :
    let a := referenceRowRun s width.val g n
    let b := runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords t)))
    (∀ j<3*width.val, a.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j))=
      b.mem.read32 (t.regs.read 2+BitVec.ofNat 64 (4*j))) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
      48≤(p-(s.sp+144#64)).toNat → a.mem.read8 p=s.mem.read8 p) ∧
    (∀ p, 12*width.val≤(p-t.regs.read 2).toNat → b.mem.read8 p=t.mem.read8 p) ∧
    a.pc=0x15826c#64 ∧ b.pc=0x1028b64#64 := by
  have A := reference_row_from_dispatch width height y m src g n s hw hs pc hwidth C hr1 hr2 scalar vector
  have B := fast_caller_row_from_entry width height y src m t K hw F P
  refine ⟨?_,A.2.1,B.2.1,A.2.2,B.2.2⟩
  intro j hj
  rw [A.1 j hj,B.1 j hj]
  exact final_word_exact width height y m src hy j hj (by have := width.isLt; omega)

#print axioms measured_caller_row_exact

end StereoApprox.Canonical
