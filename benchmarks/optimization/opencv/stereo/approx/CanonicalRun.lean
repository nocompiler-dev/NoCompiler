import CanonicalScalarControl
import RowLoops

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Exact finite map-loop composition for a contiguous output interval. A
single iteration may write any fixed number of words. This relation is used
with separately proved machine steps and a caller's per-head admission. -/
structure ExactStep (base : Arm64.State → BitVec 64) (words : Nat)
    (ref : Nat → BitVec 32) (s t : Arm64.State) : Prop where
  next : base t = base s+BitVec.ofNat 64 (4*words)
  other : ∀ p, 4*words ≤ (p-base s).toNat → t.mem.read8 p = s.mem.read8 p
  outputs : ∀ j < words, t.mem.read32 (base s+BitVec.ofNat 64 (4*j)) = ref j

def ExactTrace (step : Arm64.State → Arm64.State) (base : Arm64.State → BitVec 64) (words : Nat) :
    Nat → (Nat → BitVec 32) → Arm64.State → Prop
  | 0, _, _ => True
  | n+1, ref, s => ExactStep base words ref s (step s) ∧
      ExactTrace step base words n (fun j => ref (j+words)) (step s)

structure ExactPhase (base : Arm64.State → BitVec 64) (words n : Nat)
    (ref : Nat → BitVec 32) (s t : Arm64.State) : Prop where
  next : base t = base s+BitVec.ofNat 64 (4*words*n)
  other : ∀ p, 4*words*n ≤ (p-base s).toNat → t.mem.read8 p = s.mem.read8 p
  outputs : ∀ j < words*n, t.mem.read32 (base s+BitVec.ofNat 64 (4*j)) = ref j

/-- Earlier output words remain exact after every subsequent iteration, by
the proved outside-byte frame and the nonwrapping *size* of the row. -/
theorem exact_phase (step : Arm64.State → Arm64.State) (base : Arm64.State → BitVec 64) (words n : Nat)
    (ref : Nat → BitVec 32) (s : Arm64.State) (hs : 4*words*n < 2^64)
    (h : ExactTrace step base words n ref s) : ExactPhase base words n ref s (runN step n s) := by
  induction n generalizing s ref with
  | zero => exact ⟨by simp [runN],fun _ _ => rfl,fun _ hj => by omega⟩
  | succ n ih =>
    let s1 := step s
    have F := h.1
    have hs' : 4*words*n < 2^64 := by rw [Nat.mul_succ] at hs; omega
    have I := ih (fun j => ref (j+words)) s1 hs' h.2
    change ExactPhase base words (n+1) ref s (runN step n s1)
    refine ⟨?_,?_,?_⟩
    · rw [I.next,F.next,add_offsets,Nat.mul_succ,Nat.add_comm]
    · intro p hp
      have h0 : 4*words ≤ (p-base s).toNat := by rw [Nat.mul_succ] at hp; omega
      have h1 : 4*words*n ≤ (p-base s1).toNat := by rw [F.next]; exact shifted_outside _ _ _ _ hs hp
      exact (I.other p h1).trans (F.other p h0)
    · intro j hj
      by_cases hf : j < words
      · have H : (runN step n s1).mem.read32 (base s+BitVec.ofNat 64 (4*j)) = s1.mem.read32 (base s+BitVec.ofNat 64 (4*j)) := by
          apply read32_preserved
          intro i hi
          apply I.other
          rw [add_offsets,F.next]
          exact previous_outside _ _ _ _ hs (by omega)
        exact H.trans (F.outputs j hf)
      · have hj' : j-words < words*n := by rw [Nat.mul_succ] at hj; omega
        have he : 4*j = 4*words+4*(j-words) := by omega
        have H : base s+BitVec.ofNat 64 (4*j) = base s1+BitVec.ofNat 64 (4*(j-words)) := by rw [F.next,add_offsets,← he]
        rw [H,I.outputs _ hj']
        congr 1; omega

def standardScalarStep := execWords standardScalarWords

def rowWord (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start j : Nat) : BitVec 32 :=
  let x := start+j/3
  let p := standardPixel width.val height.val x y.val (BitVec.ofNat 16 (src x).val) (BitVec.ofNat 16 m.val)
  if j%3=0 then p.1 else if j%3=1 then p.2.1 else p.2.2

/-- Per-reached-head admission for the measured scalar loop. The input range,
Q, minimum, pointers and permissions are explicit. The theorem below proves
all stores and termination conditional on this finite invariant. -/
def StandardScalarAdmitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) : Nat → Nat → Arm64.State → Prop
  | _, 0, _ => True
  | start, n+1, s => ∃ hx : start < 2592,
      StandardScalarHead s width height ⟨start,hx⟩ y (src start) m ∧
      s.pc = 0x1581c0#64 ∧ s.regs.read 28 = BitVec.ofNat 64 width.val ∧
      StandardScalarAdmitted width height y m src (start+1) n (standardScalarStep s)

/-- A reference scalar suffix retains canonical Q and the converted disparity
row, with byte separation between all remaining source and output pixels. -/
structure StandardScalarSuffix (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) : Prop where
  head : ∀ hx : start<2592, StandardScalarHead s width height ⟨start,hx⟩ y (src start) m
  pc : s.pc=0x1581c0
  count : s.regs.read 28=BitVec.ofNat 64 width.val
  source : ∀ j<n, s.mem.read32 (scalarInputAddr s+BitVec.ofNat 64 (4*j))=
    disparity32 (BitVec.ofNat 16 (src (start+j)).val)
  reads : ∀ j<n, s.mem.canRead (scalarInputAddr s+BitVec.ofNat 64 (4*j)) 4=true
  writes : ∀ j<n, ∀ k<3, s.mem.canWrite (scalarOutBase s+BitVec.ofNat 64 (12*j+4*k)) 4=true
  separate : ∀ j<n, ∀ k<n, ∀ i<4,
    12 ≤ (scalarInputAddr s+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (scalarOutBase s+BitVec.ofNat 64 (12*k))).toNat

theorem scalar_exact_trace (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : StandardScalarAdmitted width height y m src start n s) :
    ExactTrace standardScalarStep scalarOutBase 3 n (rowWord width height y m src start) s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hx,H,hpc,_,hn⟩ := h
    have F := scalar_iteration_pixel s width height ⟨start,hx⟩ y (src start) m H hpc
    dsimp only at F
    refine ⟨?_,?_⟩
    · refine ⟨?_,F.2.2.2.2,?_⟩
      · unfold scalarOutBase standardScalarStep
        rw [F.2.1]
        change s.regs.read 11+12#64+(-4#64) = s.regs.read 11+(-4#64)+12#64
        bv_omega
      · intro j hj
        have hd : j/3=0 := by omega
        have hr : j%3=j := Nat.mod_eq_of_lt hj
        unfold standardScalarStep rowWord
        rw [hd,hr,Nat.add_zero]
        exact F.1 j hj
    · have he : (fun j => rowWord width height y m src start (j+3)) = rowWord width height y m src (start+1) := by
        funext j
        unfold rowWord
        rw [show start+(j+3)/3 = start+1+j/3 by omega,show (j+3)%3=j%3 by omega]
      rw [he]
      exact ih (start+1) (standardScalarStep s) hn

/-- All actual scalar iterations of an admitted row suffix, including exact
XYZ words and preservation of every byte outside the suffix output range. -/
theorem standard_scalar_phase (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hsize : start+n ≤ width.val) (h : StandardScalarAdmitted width height y m src start n s) :
    ExactPhase scalarOutBase 3 n (rowWord width height y m src start) s (runN standardScalarStep n s) :=
  exact_phase standardScalarStep scalarOutBase 3 n _ s (by have := width.isLt; omega) (scalar_exact_trace width height y m src start n s h)

/-- The final counted branch reaches the measured scalar exit iff the suffix
completes the width. All preceding admitted heads are at the loop PC. -/
theorem standard_scalar_phase_exit (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hn : 0<n) (hw : start+n = width.val) (h : StandardScalarAdmitted width height y m src start n s) :
    (runN standardScalarStep n s).pc = 0x15826c#64 := by
  induction n generalizing start s with
  | zero => omega
  | succ n ih =>
    obtain ⟨hx,H,hpc,hwidth,ht⟩ := h
    by_cases he : n=0
    · subst n
      have F := scalar_iteration_pixel s width height ⟨start,hx⟩ y (src start) m H hpc
      change (execWords standardScalarWords s).pc = _
      rw [F.2.2.2.1,hwidth,H.index]
      have hcount : BitVec.ofNat 64 width.val = BitVec.ofNat 64 start+1#64 := by
        have h : width.val=start+1 := by omega
        rw [h,BitVec.ofNat_add]
      rw [ite_eq_left hcount]
    · exact ih (start+1) (standardScalarStep s) (by omega) (by omega) ht

end StereoApprox.Canonical
