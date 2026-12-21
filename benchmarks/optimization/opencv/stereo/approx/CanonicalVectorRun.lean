import CanonicalVectorControl
import CanonicalRun

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def standardVectorStep := execWords standardVectorWords

def standardVectorBase (s : Arm64.State) := s.regs.read 11

/-- Conditional per-head invariant of the actual two-pixel standard phase. -/
def StandardVectorAdmitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) : Nat → Nat → Arm64.State → Prop
  | _, 0, _ => True
  | start, n+1, s => ∃ hx : start < 2592,
      StandardVectorHead s width height ⟨start,hx⟩ y src m ∧ start+1<width.val ∧
      s.pc = 0x15838c#64 ∧ s.regs.read 12 = BitVec.ofNat 64 (2*(n+1)) ∧
      StandardVectorAdmitted width height y m src (start+2) n (standardVectorStep s)

/-- Reference vector suffix with converted source, canonical Q, and explicit
separation of source and stack bytes from every remaining output block. -/
structure StandardVectorSuffix (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x15838c
  count : s.regs.read 12=BitVec.ofNat 64 (2*n)
  q : ∀ i<2, VectorLaneQ s i width height y m
  indices : ∀ i<2, lane32 (s.readVReg128 12) i=BitVec.ofNat 32 (start+i)
  source : ∀ j<n, ∀ i<2, lane32 ((s.mem.read64 (s.regs.read 10+BitVec.ofNat 64 (8*j))).zeroExtend 128) i=
    disparity32 (BitVec.ofNat 16 (src (start+2*j+i)).val)
  reads : ∀ j<n, s.mem.canRead (s.regs.read 10+BitVec.ofNat 64 (8*j)) 8=true
  writes : ∀ j<n, s.mem.canWrite (s.regs.read 11+BitVec.ofNat 64 (24*j)) 24=true
  spAligned : s.spAligned=true
  stackReads : ∀ off : Nat, off=144 ∨ off=160 ∨ off=176 →
    s.mem.canRead (s.sp+BitVec.ofNat 64 off) 16=true
  sourceSeparate : ∀ j<n, ∀ k<n, ∀ i<8,
    24 ≤ (s.regs.read 10+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i-
      (s.regs.read 11+BitVec.ofNat 64 (24*k))).toNat
  stackSeparate : ∀ off : Nat, off=144 ∨ off=160 ∨ off=176 → ∀ k<n, ∀ i<16,
    24 ≤ (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-
      (s.regs.read 11+BitVec.ofNat 64 (24*k))).toNat

theorem standard_vector_suffix_head (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) (hx : start<2592)
    (h : StandardVectorSuffix width height y m src start (n+1) s) :
    StandardVectorHead s width height ⟨start,hx⟩ y src m := by
  exact ⟨h.q,h.indices,fun i hi => by simpa using h.source 0 (by omega) i hi,
    by simpa using h.reads 0 (by omega),by simpa using h.writes 0 (by omega),
    h.spAligned,h.stackReads 160 (by decide),h.stackReads 176 (by decide),h.stackReads 144 (by decide)⟩

theorem vector_exact_trace (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : StandardVectorAdmitted width height y m src start n s) :
    ExactTrace standardVectorStep standardVectorBase 6 n (rowWord width height y m src start) s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hx,H,hw,hpc,_,hn⟩ := h
    have F := vector_iteration_pixel s width height ⟨start,hx⟩ y src m H hw hpc
    dsimp only at F
    refine ⟨?_,?_⟩
    · refine ⟨?_,F.2.2.2.2.2,?_⟩
      · unfold standardVectorBase standardVectorStep
        rw [F.2.1]; rfl
      · intro j hj
        have hi : j/3 < 2 := by omega
        have hc : j%3 < 3 := by omega
        have he : 12*(j/3)+4*(j%3)=4*j := by omega
        have R := F.1 (j/3) hi (j%3) hc
        rw [he] at R
        exact R
    · have he : (fun j => rowWord width height y m src start (j+6)) = rowWord width height y m src (start+2) := by
        funext j
        unfold rowWord
        rw [show start+(j+6)/3 = start+2+j/3 by omega,show (j+6)%3=j%3 by omega]
      rw [he]
      exact ih (start+2) (standardVectorStep s) hn

theorem standard_vector_phase (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hsize : start+2*n ≤ width.val) (h : StandardVectorAdmitted width height y m src start n s) :
    ExactPhase standardVectorBase 6 n (rowWord width height y m src start) s (runN standardVectorStep n s) :=
  exact_phase standardVectorStep standardVectorBase 6 n _ s (by have := width.isLt; omega) (vector_exact_trace width height y m src start n s h)

/-- The last actual vector B.NE sees a zero counter, and reaches the measured
vector exit. The loop may be followed by the proved scalar suffix. -/
theorem standard_vector_phase_exit (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hn : 0<n) (h : StandardVectorAdmitted width height y m src start n s) :
    (runN standardVectorStep n s).pc = 0x158460#64 := by
  induction n generalizing start s with
  | zero => omega
  | succ n ih =>
    obtain ⟨hx,H,hw,hpc,hcount,ht⟩ := h
    by_cases he : n=0
    · subst n
      have F := vector_iteration_pixel s width height ⟨start,hx⟩ y src m H hw hpc
      change (execWords standardVectorWords s).pc = _
      rw [F.2.2.2.1,hcount]
      rfl
    · exact ih (start+2) (standardVectorStep s) (by omega) ht

end StereoApprox.Canonical
