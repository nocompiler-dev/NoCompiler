import CanonicalVectorControl
import CanonicalRun
import CanonicalTransition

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

theorem reference_mem_read_mono {a b : Memory}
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

theorem reference_mem_write_mono {a b : Memory}
    (h : NoCompiler.ISA.AArch64.Typed.MemMono a b) (p : BitVec 64) (n : Nat) :
    b.canWrite p n=a.canWrite p n := by
  unfold Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm,h.1,ih]

private theorem vector_read128_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<16, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read128 p=b.read128 p := by
  unfold Memory.read128 Memory.read64
  simp only [BitVec.add_assoc]
  change a.read8 (p+15#64) ++ a.read8 (p+14#64) ++ a.read8 (p+13#64) ++
    a.read8 (p+12#64) ++ a.read8 (p+11#64) ++ a.read8 (p+10#64) ++ a.read8 (p+9#64) ++
    a.read8 (p+8#64) ++ _ = b.read8 (p+15#64) ++ b.read8 (p+14#64) ++ b.read8 (p+13#64) ++
    b.read8 (p+12#64) ++ b.read8 (p+11#64) ++ b.read8 (p+10#64) ++ b.read8 (p+9#64) ++
    b.read8 (p+8#64) ++ _
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
    h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),
    h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide)]

private theorem vector_read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

theorem standard_vector_suffix_next (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+2*(n+1)≤width.val) (hn : 0<n)
    (h : StandardVectorSuffix width height y m src start (n+1) s) :
    StandardVectorSuffix width height y m src (start+2) n (standardVectorStep s) := by
  have hw := width.isLt
  have hx : start<2592 := by omega
  have hx2 : start+1<width.val := by omega
  have H := standard_vector_suffix_head width height y m src start n s hx h
  have F := vector_iteration_pixel s width height ⟨start,hx⟩ y src m H hx2 h.pc
  have M := vector_iteration_mono s width height ⟨start,hx⟩ y src m H hx2
  let t := standardVectorStep s
  have R (r : BitVec 5) (h10 : r≠10) (h11 : r≠11) (h12 : r≠12) : t.regs.read r=s.regs.read r := by
    change (execWords standardVectorWords s).regs.read r=_
    rw [F.2.1]
    change (if r=12 then _ else if r=11 then _ else if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h12,ite_eq_right h11,ite_eq_right h10]
  have P : t.regs.read 10=s.regs.read 10+8#64 := by
    change (execWords standardVectorWords s).regs.read 10=_
    rw [F.2.1]; rfl
  have O : t.regs.read 11=s.regs.read 11+24#64 := by
    change (execWords standardVectorWords s).regs.read 11=_
    rw [F.2.1]; rfl
  have C : t.regs.read 12=BitVec.ofNat 64 (2*n) := by
    change (execWords standardVectorWords s).regs.read 12=_
    rw [F.2.1]
    change s.regs.read 12-2#64=_
    rw [h.count,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
  have sp : t.sp=s.sp := by
    change (execWords standardVectorWords s).sp=_
    exact vector_iteration_sp s width height ⟨start,hx⟩ y src m H hx2
  have srcAddr (j : Nat) : t.regs.read 10+BitVec.ofNat 64 (8*j)=
      s.regs.read 10+BitVec.ofNat 64 (8*(j+1)) := by
    rw [P,show 8#64=BitVec.ofNat 64 8 by rfl,add_offsets,show 8+8*j=8*(j+1) by omega]
  have outAddr (j : Nat) : t.regs.read 11+BitVec.ofNat 64 (24*j)=
      s.regs.read 11+BitVec.ofNat 64 (24*(j+1)) := by
    rw [O,show 24#64=BitVec.ofNat 64 24 by rfl,add_offsets,show 24+24*j=24*(j+1) by omega]
  have stack (off : Nat) (ho : off=144 ∨ off=160 ∨ off=176) :
      t.mem.read128 (t.sp+BitVec.ofNat 64 off)=s.mem.read128 (s.sp+BitVec.ofNat 64 off) := by
    rw [sp]
    apply vector_read128_frame
    intro i hi
    apply F.2.2.2.2.2
    simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.stackSeparate off ho 0 (by omega) i hi
  have live (r : BitVec 5) (hr : r.toNat<9 ∨ (16≤r.toNat ∧ r.toNat≤25) ∨ 29≤r.toNat) :
      (standardVectorStep s).readVReg128 r=s.readVReg128 r :=
    vector_iteration_live s width height ⟨start,hx⟩ y src m H hx2 r hr
  refine ⟨?_,C,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (execWords standardVectorWords s).pc=_
    have ne : BitVec.ofNat 64 (2*(n+1))≠2#64 := by
      intro e
      have J := congrArg BitVec.toNat e
      simp [Nat.mod_eq_of_lt (show 2*(n+1)<2^64 by omega)] at J
      omega
    rw [F.2.2.2.1,h.count,ite_eq_right ne]; rfl
  · intro i hi
    have Q := h.q i hi
    exact ⟨by rw [live 31 (by decide)]; exact Q.y,
      by rw [live 1 (by decide)]; exact Q.q00,
      by rw [live 2 (by decide)]; exact Q.q01,
      by rw [live 3 (by decide)]; exact Q.q02,
      by rw [live 30 (by decide)]; exact Q.q03,
      by rw [live 5 (by decide)]; exact Q.q10,
      by rw [live 6 (by decide)]; exact Q.q11,
      by rw [live 7 (by decide)]; exact Q.q12,
      by rw [live 29 (by decide)]; exact Q.q13,
      by rw [live 17 (by decide)]; exact Q.q20,
      by rw [live 18 (by decide)]; exact Q.q21,
      by rw [live 19 (by decide)]; exact Q.q22,
      by rw [stack 176 (by decide)]; exact Q.q23,
      by rw [live 21 (by decide)]; exact Q.q30,
      by rw [live 22 (by decide)]; exact Q.q31,
      by rw [live 23 (by decide)]; exact Q.q32,
      by rw [stack 160 (by decide)]; exact Q.q33,
      by rw [stack 144 (by decide)]; exact Q.min,
      (R 16 (by decide) (by decide) (by decide)).trans Q.epsilon,
      (congrArg (fun v : BitVec 64 => v.truncate 32) (R 17 (by decide) (by decide) (by decide))).trans Q.bigZ⟩
  · intro i hi
    change lane32 ((execWords standardVectorWords s).readVReg128 12) i=_
    rw [F.2.2.2.2.1 i hi,h.indices i hi,show 2#32=BitVec.ofNat 32 2 by rfl,← BitVec.ofNat_add,
      show start+i+2=start+2+i by omega]
  · intro j hj i hi
    rw [srcAddr]
    have E : t.mem.read64 (s.regs.read 10+BitVec.ofNat 64 (8*(j+1)))=
        s.mem.read64 (s.regs.read 10+BitVec.ofNat 64 (8*(j+1))) := by
      apply vector_read64_frame
      intro k hk
      apply F.2.2.2.2.2
      simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.sourceSeparate (j+1) (by omega) 0 (by omega) k hk
    rw [E,show start+2+2*j+i=start+2*(j+1)+i by omega]
    exact h.source (j+1) (by omega) i hi
  · intro j hj
    rw [srcAddr]
    exact reference_mem_read_mono M _ _ (h.reads (j+1) (by omega))
  · intro j hj
    rw [outAddr]
    exact (reference_mem_write_mono M _ _).trans (h.writes (j+1) (by omega))
  · unfold State.spAligned
    rw [sp]
    exact h.spAligned
  · intro off ho
    rw [sp]
    exact reference_mem_read_mono M _ _ (h.stackReads off ho)
  · intro j hj k hk i hi
    rw [srcAddr,outAddr]
    exact h.sourceSeparate (j+1) (by omega) (k+1) (by omega) i hi
  · intro off ho k hk i hi
    rw [sp,outAddr]
    exact h.stackSeparate off ho (k+1) (by omega) i hi

/-- A single reference vector entry establishes every counted loop head. -/
theorem standard_vector_suffix_admitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+2*n≤width.val) (h : StandardVectorSuffix width height y m src start n s) :
    StandardVectorAdmitted width height y m src start n s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    have hx : start<2592 := by have := width.isLt; omega
    refine ⟨hx,standard_vector_suffix_head width height y m src start n s hx h,
      by omega,h.pc,h.count,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      exact ih (start+2) (standardVectorStep s) (by omega)
        (standard_vector_suffix_next width height y m src start (n+1) s hs (by omega) h)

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

/-- The counted reference vector loop preserves all non-pointer/count GPRs
and the stack pointer needed by the measured scalar dispatch. -/
theorem standard_vector_phase_frame (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : StandardVectorAdmitted width height y m src start n s) :
    (∀ r : BitVec 5, r≠10 → r≠11 → r≠12 →
      (runN standardVectorStep n s).regs.read r=s.regs.read r) ∧
    (runN standardVectorStep n s).sp=s.sp := by
  induction n generalizing start s with
  | zero => exact ⟨fun _ _ _ _ => rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hx,H,hw,hpc,_,hn⟩ := h
    have F := vector_iteration_pixel s width height ⟨start,hx⟩ y src m H hw hpc
    have I := ih (start+2) (standardVectorStep s) hn
    refine ⟨?_,I.2.trans (vector_iteration_sp s width height ⟨start,hx⟩ y src m H hw)⟩
    intro r h10 h11 h12
    refine (I.1 r h10 h11 h12).trans ?_
    change (execWords standardVectorWords s).regs.read r=_
    rw [F.2.1]
    change (if r=12 then _ else if r=11 then _ else if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h12,ite_eq_right h11,ite_eq_right h10]

/-- Access permissions and non-lazy-free source bytes remain available
throughout the complete vector phase. -/
theorem standard_vector_phase_read (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : StandardVectorAdmitted width height y m src start n s)
    (p : BitVec 64) (bytes : Nat) (hr : s.mem.canRead p bytes=true) :
    (runN standardVectorStep n s).mem.canRead p bytes=true := by
  induction n generalizing start s with
  | zero => exact hr
  | succ n ih =>
    obtain ⟨hx,H,hw,_,_,hn⟩ := h
    exact ih (start+2) (standardVectorStep s) hn
      (reference_mem_read_mono (vector_iteration_mono s width height ⟨start,hx⟩ y src m H hw) p bytes hr)

/-- From a single vector entry, the actual counted phase and measured
dispatch establish the scalar cut's PC, memory and output-base relation. -/
theorem standard_vector_scalar_dispatch (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : Arm64.State)
    (hg : 0<g) (hn : 0<n) (hs : 2*g+n=width.val)
    (h : StandardVectorSuffix width height y m src 0 g s)
    (hbase : s.regs.read 27=standardVectorBase s)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (hr : s.mem.canRead (s.sp+96#64) 8=true)
    (hc : s.mem.read64 (s.sp+96#64)=BitVec.ofNat 64 (2*g))
    (sep : ∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-standardVectorBase s).toNat) :
    let b := runN standardVectorStep g s
    let c := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) b
    c.pc=0x1581c0#64 ∧ c.mem=b.mem ∧
    c.regs.read 10=BitVec.ofNat 64 (2*g) ∧
    scalarOutBase c=standardVectorBase s+BitVec.ofNat 64 (24*g) := by
  have hw := width.isLt
  have H := standard_vector_suffix_admitted width height y m src 0 g s (by omega) h
  have F := standard_vector_phase_frame width height y m src 0 g s H
  have P := standard_vector_phase width height y m src 0 g s (by omega) H
  let b := runN standardVectorStep g s
  have sp : b.sp=s.sp := F.2
  have R : b.mem.canRead (b.sp+96#64) 8=true := by
    rw [sp]
    exact standard_vector_phase_read width height y m src 0 g s H _ _ hr
  have count : b.mem.read64 (b.sp+96#64)=BitVec.ofNat 64 (2*g) := by
    rw [sp,←hc]
    apply vector_read64_frame
    intro i hi
    exact P.other _ (by simpa only [show 4*(6*g)=24*g by omega] using sep i hi)
  have ne : BitVec.ofNat 64 (2*g)≠b.regs.read 28 := by
    rw [F.1 28 (by decide) (by decide) (by decide),hwidth]
    intro e
    have E := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 2*g<2^64 by omega),
      Nat.mod_eq_of_lt (show width.val<2^64 by omega)] at E
    omega
  have aligned : b.spAligned=true := by unfold State.spAligned; rw [sp]; exact h.spAligned
  have D := standard_vector_to_scalar b (2*g) (by omega)
    (standard_vector_phase_exit width height y m src 0 g s hg H) aligned R count ne
  dsimp only
  refine ⟨D.1,D.2.1,D.2.2.1,?_⟩
  rw [D.2.2.2,F.1 27 (by decide) (by decide) (by decide),hbase,show 12*(2*g)=24*g by omega]

/-- Even-width reference row reaches the actual row exit without a scalar
suffix, preserving the vector output and outside-output memory. -/
theorem standard_vector_only_row (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g : Nat) (s : Arm64.State)
    (hg : 0<g) (hs : 2*g=width.val)
    (h : StandardVectorSuffix width height y m src 0 g s)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (hr : s.mem.canRead (s.sp+96#64) 8=true)
    (hc : s.mem.read64 (s.sp+96#64)=BitVec.ofNat 64 (2*g))
    (sep : ∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-standardVectorBase s).toNat) :
    let b := runN standardVectorStep g s
    let c := execWords (standardVectorExitWords.take 4) b
    (∀ j<3*width.val, c.mem.read32 (standardVectorBase s+BitVec.ofNat 64 (4*j)) =
      rowWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-standardVectorBase s).toNat → c.mem.read8 p=s.mem.read8 p) ∧
    c.pc=0x15826c#64 := by
  have H := standard_vector_suffix_admitted width height y m src 0 g s (by omega) h
  have F := standard_vector_phase_frame width height y m src 0 g s H
  have P := standard_vector_phase width height y m src 0 g s (by omega) H
  let b := runN standardVectorStep g s
  have sp : b.sp=s.sp := F.2
  have R : b.mem.canRead (b.sp+96#64) 8=true := by
    rw [sp]
    exact standard_vector_phase_read width height y m src 0 g s H _ _ hr
  have count : b.mem.read64 (b.sp+96#64)=BitVec.ofNat 64 (2*g) := by
    rw [sp,←hc]
    apply vector_read64_frame
    intro i hi
    exact P.other _ (by simpa only [show 4*(6*g)=24*g by omega] using sep i hi)
  have aligned : b.spAligned=true := by unfold State.spAligned; rw [sp]; exact h.spAligned
  have D := vector_exit_prefix b aligned R
  have eq : b.mem.read64 (b.sp+96#64)=b.regs.read 28 := by
    rw [count,F.1 28 (by decide) (by decide) (by decide),hwidth,hs]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro j hj; rw [D.2.2.1]; exact P.outputs j (by omega)
  · intro p hp; rw [D.2.2.1]; exact P.other p (by omega)
  · rw [D.2.2.2,ite_eq_left eq,standard_vector_phase_exit width height y m src 0 g s hg H]
    decide

/-- Scalar-tail live SIMD values survive every reference vector iteration. -/
theorem standard_vector_phase_live (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : StandardVectorAdmitted width height y m src start n s)
    (r : BitVec 5) (hr : r.toNat<9 ∨ (16≤r.toNat ∧ r.toNat≤25) ∨ 29≤r.toNat) :
    (runN standardVectorStep n s).readVReg128 r=s.readVReg128 r := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hx,H,hw,_,_,hn⟩ := h
    exact (ih (start+2) (standardVectorStep s) hn).trans
      (vector_iteration_live s width height ⟨start,hx⟩ y src m H hw r hr)

/-- The complete vector phase preserves the permissions of every output byte. -/
theorem standard_vector_phase_write (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : StandardVectorAdmitted width height y m src start n s)
    (p : BitVec 64) (bytes : Nat) :
    (runN standardVectorStep n s).mem.canWrite p bytes=s.mem.canWrite p bytes := by
  induction n generalizing start s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hx,H,hw,_,_,hn⟩ := h
    exact (ih (start+2) (standardVectorStep s) hn).trans
      (reference_mem_write_mono (vector_iteration_mono s width height ⟨start,hx⟩ y src m H hw) p bytes)

/-- Scalar constants retained at a reference vector entry, including the
unbroadcast coefficients and the original scalar minimum. -/
structure ScalarTailConstants (s : Arm64.State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) : Prop where
  y : s.readVReg64 0 = index64 y.val
  q0 : s.readVReg64 8 = 0
  q00 : s.readVReg64 1 = 0x3ff0000000000000
  q01 : s.readVReg64 2 = 0
  q02 : s.readVReg64 3 = 0
  q03 : s.readVReg64 4 = center64 width.val
  q10 : s.readVReg64 5 = 0
  q11 : s.readVReg64 6 = 0x3ff0000000000000
  q12 : s.readVReg64 7 = 0
  q13 : s.readVReg64 16 = center64 height.val
  q20 : s.readVReg64 17 = 0
  q21 : s.readVReg64 18 = 0
  q22 : s.readVReg64 19 = 0
  q23 : s.readVReg64 20 = 0x408f400000000000
  q30 : s.readVReg64 21 = 0
  q31 : s.readVReg64 22 = 0
  q32 : s.readVReg64 23 = 0x4024000000000000
  q33 : s.readVReg64 24 = 0
  minimum : s.readVReg64 25 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
  epsilon : s.regs.read 16 = epsilon64
  bigZ : (s.regs.read 17).truncate 32 = 0x461c4000

/-- Initial converted-source and output contract for the scalar remainder. -/
structure ScalarTailMemory (s : Arm64.State) (src : Nat → Fin 65536)
    (g n : Nat) (outBase : BitVec 64) : Prop where
  source : ∀ j<n, s.mem.read32 (s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j)))=
    disparity32 (BitVec.ofNat 16 (src (2*g+j)).val)
  reads : ∀ j<n, s.mem.canRead (s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))) 4=true
  writes : ∀ j<n, ∀ k<3,
    s.mem.canWrite (outBase+BitVec.ofNat 64 (12*(2*g+j)+4*k)) 4=true
  vectorSeparate : ∀ j<n, ∀ i<4,
    24*g≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+BitVec.ofNat 64 i-outBase).toNat
  scalarSeparate : ∀ j<n, ∀ k<n, ∀ i<4,
    12≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+BitVec.ofNat 64 i-
      (outBase+BitVec.ofNat 64 (12*(2*g+k)))).toNat

private theorem scalar_tail_offset (x : Nat) :
    (BitVec.ofNat 64 x <<< 2)=BitVec.ofNat 64 (4*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul]
  change BitVec.ofNat 64 x * 4#64=4#64 * BitVec.ofNat 64 x
  exact BitVec.mul_comm _ _

/-- The actual mixed-row scalar suffix contract follows from the vector entry
and the initial row data, constants and access/separation contracts. -/
theorem standard_vector_scalar_suffix (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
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
    StandardScalarSuffix width height y m src (2*g) n
      (execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1)
        (runN standardVectorStep g s)) := by
  have H := standard_vector_suffix_admitted width height y m src 0 g s (by omega) h
  have F := standard_vector_phase_frame width height y m src 0 g s H
  have P := standard_vector_phase width height y m src 0 g s (by omega) H
  let b := runN standardVectorStep g s
  let c := execWords (standardVectorExitWords ++ standardScalarEntryWords.drop 1) b
  have D := standard_vector_scalar_dispatch width height y m src g n s hg hn hs h hbase hwidth hr hc sep
  have R : b.mem.canRead (b.sp+96#64) 8=true := by
    rw [F.2]
    exact standard_vector_phase_read width height y m src 0 g s H _ _ hr
  have aligned : b.spAligned=true := by unfold State.spAligned; rw [F.2]; exact h.spAligned
  have T := standard_vector_to_scalar_frame b aligned R
  have reg (r : BitVec 5) (h10 : r≠10) (h11 : r≠11) (h12 : r≠12) :
      c.regs.read r=s.regs.read r :=
    (T.1 r h10 h11).trans (F.1 r h10 h11 h12)
  have live (r : BitVec 5) (h9 : r≠9) (hr : r.toNat<9 ∨ (16≤r.toNat ∧ r.toNat≤25)) :
      c.readVReg64 r=s.readVReg64 r :=
    (T.2.1 r h9).trans (congrArg (fun v : BitVec 128 => v.truncate 64)
      (standard_vector_phase_live width height y m src 0 g s H r (by omega)))
  have inp (j : Nat) : scalarInputAddr c+BitVec.ofNat 64 (4*j)=
      s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j)) := by
    unfold scalarInputAddr
    rw [reg 9 (by decide) (by decide) (by decide),D.2.2.1,scalar_tail_offset,
      add_offsets,show 4*(2*g)+4*j=4*(2*g+j) by omega]
  have out (j k : Nat) : scalarOutBase c+BitVec.ofNat 64 (12*j+4*k)=
      standardVectorBase s+BitVec.ofNat 64 (12*(2*g+j)+4*k) := by
    rw [D.2.2.2,add_offsets,show 24*g+(12*j+4*k)=12*(2*g+j)+4*k by omega]
  have values (j : Nat) (hj : j<n) : c.mem.read32 (scalarInputAddr c+BitVec.ofNat 64 (4*j))=
      disparity32 (BitVec.ofNat 16 (src (2*g+j)).val) := by
    rw [inp,D.2.1]
    have E : b.mem.read32 (s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))) =
        s.mem.read32 (s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))) := by
      apply read32_preserved
      intro i hi
      exact P.other _ (by simpa only [show 4*(6*g)=24*g by omega] using M.vectorSeparate j hj i hi)
    rw [E]; exact M.source j hj
  have reads (j : Nat) (hj : j<n) : c.mem.canRead (scalarInputAddr c+BitVec.ofNat 64 (4*j)) 4=true := by
    rw [inp,D.2.1]
    exact standard_vector_phase_read width height y m src 0 g s H _ _ (M.reads j hj)
  have writes (j : Nat) (hj : j<n) (k : Nat) (hk : k<3) :
      c.mem.canWrite (scalarOutBase c+BitVec.ofNat 64 (12*j+4*k)) 4=true := by
    rw [out,D.2.1,standard_vector_phase_write width height y m src 0 g s H]
    exact M.writes j hj k hk
  refine ⟨?_,D.1,(reg 28 (by decide) (by decide) (by decide)).trans hwidth,values,reads,writes,?_⟩
  · intro hx
    have outY : scalarOutBase c+4#64=c.regs.read 11 := by unfold scalarOutBase; bv_omega
    have outZ : scalarOutBase c+8#64=c.regs.read 11+4#64 := by unfold scalarOutBase; bv_omega
    constructor
    · simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using reads 0 hn
    · simpa only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using values 0 hn
    · exact D.2.2.1
    · rw [live 0 (by decide) (by decide)]; exact Q.y
    · rw [live 8 (by decide) (by decide)]; exact Q.q0
    · exact T.2.2
    · rw [live 1 (by decide) (by decide)]; exact Q.q00
    · rw [live 2 (by decide) (by decide)]; exact Q.q01
    · rw [live 3 (by decide) (by decide)]; exact Q.q02
    · rw [live 4 (by decide) (by decide)]; exact Q.q03
    · rw [live 5 (by decide) (by decide)]; exact Q.q10
    · rw [live 6 (by decide) (by decide)]; exact Q.q11
    · rw [live 7 (by decide) (by decide)]; exact Q.q12
    · rw [live 16 (by decide) (by decide)]; exact Q.q13
    · rw [live 17 (by decide) (by decide)]; exact Q.q20
    · rw [live 18 (by decide) (by decide)]; exact Q.q21
    · rw [live 19 (by decide) (by decide)]; exact Q.q22
    · rw [live 20 (by decide) (by decide)]; exact Q.q23
    · rw [live 21 (by decide) (by decide)]; exact Q.q30
    · rw [live 22 (by decide) (by decide)]; exact Q.q31
    · rw [live 23 (by decide) (by decide)]; exact Q.q32
    · rw [live 24 (by decide) (by decide)]; exact Q.q33
    · rw [live 25 (by decide) (by decide)]; exact Q.minimum
    · rw [reg 16 (by decide) (by decide) (by decide)]; exact Q.epsilon
    · rw [reg 17 (by decide) (by decide) (by decide)]; exact Q.bigZ
    · simpa only [Nat.mul_zero,Nat.add_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using writes 0 hn 0 (by decide)
    · rw [←outY]; exact writes 0 hn 1 (by decide)
    · rw [←outZ]; exact writes 0 hn 2 (by decide)
  · intro j hj k hk i hi
    have E := out k 0
    simp only [Nat.mul_zero,Nat.add_zero] at E
    rw [inp,E]
    exact M.scalarSeparate j hj k hk i hi

end StereoApprox.Canonical
