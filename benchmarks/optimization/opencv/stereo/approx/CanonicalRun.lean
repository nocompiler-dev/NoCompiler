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

private theorem scalar_suffix_read {a b : Memory}
    (h : NoCompiler.ISA.AArch64.Typed.MemMono a b) (p : BitVec 64) (n : Nat)
    (hr : a.canRead p n=true) : b.canRead p n=true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree,Bool.and_eq_true] at hr ⊢
    have tail := ih (p+1#64) (by simp only [Memory.canRead,Bool.and_eq_true]; exact ⟨hr.1.2,hr.2.2⟩)
    simp only [Memory.canRead,Bool.and_eq_true] at tail
    refine ⟨⟨?_,tail.1⟩,?_,tail.2⟩
    · rw [h.1 p]; exact hr.1.1
    · cases e : b.isLazyFree p
      · rfl
      · have H := h.2 p e; rw [H] at hr; simp at hr

private theorem scalar_suffix_write {a b : Memory}
    (h : NoCompiler.ISA.AArch64.Typed.MemMono a b) (p : BitVec 64) (n : Nat) :
    b.canWrite p n=a.canWrite p n := by
  unfold Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm,h.1,ih]

private theorem scalar_shift_next (a : BitVec 64) : ((a+1#64) <<< 2)=(a <<< 2)+4#64 := by
  rw [BitVec.shiftLeft_add_distrib]
  rfl

private theorem standard_scalar_suffix_next_cut (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s t : Arm64.State)
    (hs : start+n+1=width.val) (hn : 0<n)
    (h : StandardScalarSuffix width height y m src start (n+1) s)
    (regs : t.regs = (s.regs.write 10 (s.regs.read 10+1#64)).write 11 (s.regs.read 11+12#64))
    (pc : t.pc = (if s.regs.read 28 = s.regs.read 10+1#64 then 0x15826c#64 else 0x1581c0#64))
    (frame : ∀ a, 12 ≤ (a-scalarOutBase s).toNat → t.mem.read8 a = s.mem.read8 a)
    (live : ∀ r : BitVec 5, r≠26 → r≠27 → r≠28 → r≠29 → r≠30 → t.readVReg64 r=s.readVReg64 r)
    (mono : NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem) :
    StandardScalarSuffix width height y m src (start+1) n t := by
  have hw := width.isLt
  have hx : start<2592 := by omega
  have H := h.head hx
  have R (r : BitVec 5) (h10 : r≠10) (h11 : r≠11) : t.regs.read r=s.regs.read r := by
    rw [regs]
    change (if r=11 then _ else if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h11,ite_eq_right h10]
  have I : t.regs.read 10=BitVec.ofNat 64 (start+1) := by
    rw [regs]
    change s.regs.read 10+1#64=_
    rw [H.index,BitVec.ofNat_add]
  have O : scalarOutBase t=scalarOutBase s+12#64 := by
    unfold scalarOutBase
    rw [regs]
    change s.regs.read 11+12#64+(-4#64)=_
    bv_omega
  have input : scalarInputAddr t=scalarInputAddr s+4#64 := by
    unfold scalarInputAddr
    rw [R 9 (by decide) (by decide),I,H.index,BitVec.ofNat_add,scalar_shift_next,BitVec.add_assoc]
  have srcAddr (j : Nat) : scalarInputAddr t+BitVec.ofNat 64 (4*j)=
      scalarInputAddr s+BitVec.ofNat 64 (4*(j+1)) := by
    rw [input,show 4#64=BitVec.ofNat 64 4 by rfl,add_offsets,show 4+4*j=4*(j+1) by omega]
  have outAddr (j k : Nat) : scalarOutBase t+BitVec.ofNat 64 (12*j+4*k)=
      scalarOutBase s+BitVec.ofNat 64 (12*(j+1)+4*k) := by
    rw [O,show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets,show 12+(12*j+4*k)=12*(j+1)+4*k by omega]
  have values (j : Nat) (hj : j<n) : t.mem.read32 (scalarInputAddr t+BitVec.ofNat 64 (4*j))=
      disparity32 (BitVec.ofNat 16 (src (start+1+j)).val) := by
    rw [srcAddr]
    have E : t.mem.read32 (scalarInputAddr s+BitVec.ofNat 64 (4*(j+1)))=
        s.mem.read32 (scalarInputAddr s+BitVec.ofNat 64 (4*(j+1))) := by
      apply read32_preserved
      intro i hi
      apply frame
      simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.separate (j+1) (by omega) 0 (by omega) i hi
    rw [E,show start+1+j=start+(j+1) by omega]
    exact h.source (j+1) (by omega)
  have rd (j : Nat) (hj : j<n) : t.mem.canRead (scalarInputAddr t+BitVec.ofNat 64 (4*j)) 4=true := by
    rw [srcAddr]
    exact scalar_suffix_read mono _ _ (h.reads (j+1) (by omega))
  have wr (j : Nat) (hj : j<n) (k : Nat) (hk : k<3) :
      t.mem.canWrite (scalarOutBase t+BitVec.ofNat 64 (12*j+4*k)) 4=true := by
    rw [outAddr]
    exact (scalar_suffix_write mono _ _).trans (h.writes (j+1) (by omega) k hk)
  refine ⟨?_,?_,(R 28 (by decide) (by decide)).trans h.count,values,rd,wr,?_⟩
  · intro hx'
    have G (r : BitVec 5) (hr : r.toNat<26) : t.readVReg64 r=s.readVReg64 r := by
      apply live <;> intro e <;> subst r <;> contradiction
    have outY : scalarOutBase t+4#64=t.regs.read 11 := by unfold scalarOutBase; bv_omega
    have outZ : scalarOutBase t+8#64=t.regs.read 11+4#64 := by unfold scalarOutBase; bv_omega
    constructor
    · simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using rd 0 hn
    · simpa only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using values 0 hn
    · exact I
    · rw [G 0 (by decide)]; exact H.y
    · rw [G 8 (by decide)]; exact H.q0
    · rw [G 9 (by decide)]; exact H.one
    · rw [G 1 (by decide)]; exact H.q00
    · rw [G 2 (by decide)]; exact H.q01
    · rw [G 3 (by decide)]; exact H.q02
    · rw [G 4 (by decide)]; exact H.q03
    · rw [G 5 (by decide)]; exact H.q10
    · rw [G 6 (by decide)]; exact H.q11
    · rw [G 7 (by decide)]; exact H.q12
    · rw [G 16 (by decide)]; exact H.q13
    · rw [G 17 (by decide)]; exact H.q20
    · rw [G 18 (by decide)]; exact H.q21
    · rw [G 19 (by decide)]; exact H.q22
    · rw [G 20 (by decide)]; exact H.q23
    · rw [G 21 (by decide)]; exact H.q30
    · rw [G 22 (by decide)]; exact H.q31
    · rw [G 23 (by decide)]; exact H.q32
    · rw [G 24 (by decide)]; exact H.q33
    · rw [G 25 (by decide)]; exact H.minimum
    · rw [R 16 (by decide) (by decide)]; exact H.epsilon
    · rw [R 17 (by decide) (by decide)]; exact H.bigZ
    · simpa only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using wr 0 hn 0 (by decide)
    · rw [←outY]; exact wr 0 hn 1 (by decide)
    · rw [←outZ]; exact wr 0 hn 2 (by decide)
  · have ne : s.regs.read 28 ≠ s.regs.read 10+1#64 := by
      rw [h.count,H.index,← BitVec.ofNat_add]
      intro e
      have J := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show width.val<2^64 by omega),
        Nat.mod_eq_of_lt (show start+1<2^64 by omega)] at J
      omega
    rw [pc,ite_eq_right ne]
    rfl
  · intro j hj k hk i hi
    have O0 := outAddr k 0
    simp only [Nat.mul_zero,Nat.add_zero] at O0
    rw [srcAddr,O0]
    exact h.separate (j+1) (by omega) (k+1) (by omega) i hi

theorem standard_scalar_suffix_next (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n+1=width.val) (hn : 0<n)
    (h : StandardScalarSuffix width height y m src start (n+1) s) :
    StandardScalarSuffix width height y m src (start+1) n (standardScalarStep s) := by
  have hx : start<2592 := by have := width.isLt; omega
  have H := h.head hx
  have F := scalar_iteration_pixel s width height ⟨start,hx⟩ y (src start) m H h.pc
  have L := scalar_iteration_live s width height ⟨start,hx⟩ y (src start) m H
  exact standard_scalar_suffix_next_cut width height y m src start n s (standardScalarStep s)
    hs hn h F.2.1 F.2.2.2.1 F.2.2.2.2 L.1 L.2

/-- One reference suffix entry entails every reached scalar head. -/
theorem standard_scalar_suffix_admitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n=width.val) (h : StandardScalarSuffix width height y m src start n s) :
    StandardScalarAdmitted width height y m src start n s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    have hx : start<2592 := by have := width.isLt; omega
    refine ⟨hx,h.head hx,h.pc,h.count,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      exact ih (start+1) (standardScalarStep s) (by omega)
        (standard_scalar_suffix_next width height y m src start (n+1) s (by omega) (by omega) h)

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
