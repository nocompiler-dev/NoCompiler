import CanonicalCallerLoop
import CanonicalRun

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem fallback_step (s : Arm64.State) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : FallbackLoopHead s width height x y d m) :
    let t := fallbackStep s
    ExactStep fallbackOutBase 3
      (fun j =>
        let p := fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
        if j=0 then p.1 else if j=1 then p.2.1 else p.2.2) s t ∧
    t.regs.read 8=s.regs.read 8-1#64 ∧
    t.pc=(if s.regs.read 8=1 then 0x1028b64 else 0x1028f40) := by
  let a := fallbackBodyOrSkip s
  have B := fallback_body_or_skip s width height x y d m h
  have A := fallback_advance a B.2.2.2.2
  change ExactStep fallbackOutBase 3 _ s (execWords fallbackAdvanceWords a) ∧ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · unfold fallbackOutBase
    rw [A.1,B.2.1]
    bv_omega
  · intro p hp
    rw [A.2.2.2.1]
    exact B.1.2.2.2 p hp
  · intro j hj
    rw [A.2.2.2.1]
    have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases with rfl|rfl|rfl
    · change a.mem.read32 (fallbackOutBase s+0#64) = _
      rw [BitVec.add_zero]
      exact B.1.1
    · change a.mem.read32 (fallbackOutBase s+4#64) = _
      exact B.1.2.1
    · change a.mem.read32 (fallbackOutBase s+8#64) = _
      exact B.1.2.2.1
  · exact A.2.2.1.trans (congrArg (fun v : BitVec 64 => v-1#64) B.2.2.2.1)
  · change (execWords fallbackAdvanceWords a).pc = _
    rw [A.2.2.2.2,B.2.2.2.1]

/-- The next source and coordinate addresses advance in lockstep with the output. -/
theorem fallback_step_pointers (s : Arm64.State) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : FallbackLoopHead s width height x y d m) :
    let t := fallbackStep s
    t.regs.read 10=s.regs.read 10+2#64 ∧
    t.regs.read 11=s.regs.read 11+4#64 ∧ fallbackOutBase t=fallbackOutBase s+12#64 := by
  have B := fallback_body_or_skip s width height x y d m h
  have A := fallback_advance (fallbackBodyOrSkip s) B.2.2.2.2
  have F := fallback_step_frame s width height x y d m h
  have S := fallback_step s width height x y d m h
  exact ⟨F.1,A.2.1.trans (congrArg (fun v : BitVec 64 => v+4#64) B.2.2.1),S.1.next⟩

/-- Entry contract for the remaining suffix, with separation from every output pixel. -/
structure FallbackSuffixInputs (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x1028f40
  count : s.regs.read 8=BitVec.ofNat 64 n
  cap : s.readVReg64 13=0x3fe4000000000000
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  min : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  coordY : s.readVReg64 1=evalFpCvt32To64 (axis32 height.val y.val)
  source : ∀ j<n, s.mem.readSized .H16 true (s.regs.read 10+BitVec.ofNat 64 (2*j))=
    (BitVec.ofNat 16 (src (start+j)).val).signExtend 64
  sourceRead : ∀ j<n, s.mem.canRead (s.regs.read 10+BitVec.ofNat 64 (2*j)) 2=true
  coordX : ∀ j<n, s.mem.read32 (s.regs.read 11+BitVec.ofNat 64 (4*j))=axis32 width.val (start+j)
  coordRead : ∀ j<n, s.mem.canRead (s.regs.read 11+BitVec.ofNat 64 (4*j)) 4=true
  outPair : ∀ j<n, s.mem.canWrite (fallbackOutBase s+BitVec.ofNat 64 (12*j)) 8=true
  outZ : ∀ j<n, s.mem.canWrite (fallbackOutBase s+BitVec.ofNat 64 (12*j+8)) 4=true
  separateSource : ∀ j<n, ∀ k<n, ∀ i<2,
    12 ≤ (s.regs.read 10+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (fallbackOutBase s+BitVec.ofNat 64 (12*k))).toNat
  separateX : ∀ j<n, ∀ k<n, ∀ i<4,
    12 ≤ (s.regs.read 11+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (fallbackOutBase s+BitVec.ofNat 64 (12*k))).toNat

structure FallbackSuffix (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) : Prop
    extends FallbackSuffixInputs width height y m src start n s where
  pre : ∀ j<n, ∀ k<3,
    s.mem.read32 (fallbackOutBase s+BitVec.ofNat 64 (12*j+4*k))=
      let p := fastPrePixel width.val height.val (start+j) y.val
        (BitVec.ofNat 16 (src (start+j)).val) (BitVec.ofNat 16 m.val)
      if k=0 then p.1 else if k=1 then p.2.1 else p.2.2

theorem fallback_suffix_head (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) (hx : start<2592)
    (h : FallbackSuffix width height y m src start (n+1) s) :
    FallbackLoopHead s width height ⟨start,hx⟩ y (src start) m := by
  have Z : fallbackOutBase s+8#64=s.regs.read 9 := by unfold fallbackOutBase; bv_omega
  refine ⟨⟨h.pc,?_,?_,h.cap,h.one,h.z,h.sentinel,h.min,h.coordY,?_,?_,?_,?_⟩,?_⟩
  · simpa using h.source 0 (by omega)
  · simpa using h.sourceRead 0 (by omega)
  · simpa using h.coordX 0 (by omega)
  · simpa using h.coordRead 0 (by omega)
  · simpa using h.outPair 0 (by omega)
  · rw [← Z]; exact h.outZ 0 (by omega)
  · exact ⟨by simpa using h.pre 0 (by omega) 0 (by decide),
      by simpa using h.pre 0 (by omega) 1 (by decide),
      by simpa using h.pre 0 (by omega) 2 (by decide)⟩

set_option maxHeartbeats 3000000 in
theorem fallback_suffix_next (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n+1 ≤ width.val) (hn : 0<n)
    (h : FallbackSuffix width height y m src start (n+1) s) :
    FallbackSuffix width height y m src (start+1) n (fallbackStep s) := by
  have hw := width.isLt
  have hx : start<2592 := by omega
  have H := fallback_suffix_head width height y m src start n s hx h
  have F := fallback_step_frame s width height ⟨start,hx⟩ y (src start) m H
  have P := fallback_step_pointers s width height ⟨start,hx⟩ y (src start) m H
  have S := fallback_step s width height ⟨start,hx⟩ y (src start) m H
  let t := fallbackStep s
  have srcAddr (j : Nat) : t.regs.read 10+BitVec.ofNat 64 (2*j)=
      s.regs.read 10+BitVec.ofNat 64 (2*(j+1)) := by
    rw [P.1,show 2#64=BitVec.ofNat 64 2 by rfl,add_offsets]
    rw [show 2 + 2*j = 2*(j+1) by omega]
  have xAddr (j : Nat) : t.regs.read 11+BitVec.ofNat 64 (4*j)=
      s.regs.read 11+BitVec.ofNat 64 (4*(j+1)) := by
    rw [P.2.1,show 4#64=BitVec.ofNat 64 4 by rfl,add_offsets]
    rw [show 4 + 4*j = 4*(j+1) by omega]
  have outAddr (j k : Nat) : fallbackOutBase t+BitVec.ofNat 64 (12*j+k)=
      fallbackOutBase s+BitVec.ofNat 64 (12*(j+1)+k) := by
    rw [P.2.2,show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets]
    rw [show 12 + (12*j+k) = 12*(j+1)+k by omega]
  have out0 (j : Nat) : fallbackOutBase t+BitVec.ofNat 64 (12*j)=
      fallbackOutBase s+BitVec.ofNat 64 (12*(j+1)) := by simpa using outAddr j 0
  have oldPC : t.pc=0x1028f40 := by
    rw [S.2.2,h.count,ite_eq_right]
    intro e
    have E := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt (show n+1<2^64 by omega)] at E
    omega
  have oldCount : t.regs.read 8=BitVec.ofNat 64 n := by
    rw [S.2.1,h.count,BitVec.ofNat_add]
    bv_omega
  refine ⟨⟨oldPC,oldCount,(F.2.2.2.1 13 (by decide)).trans h.cap,
    (F.2.2.2.1 14 (by decide)).trans h.one,F.2.1.trans h.z,
    (congrArg (fun v : BitVec 64 => v.truncate 32) F.2.2.1).trans h.sentinel,
    (F.2.2.2.1 0 (by decide)).trans h.min,(F.2.2.2.1 1 (by decide)).trans h.coordY,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro j hj
    rw [srcAddr]
    have B (i : Nat) (hi : i<2) : t.mem.read8 (s.regs.read 10+BitVec.ofNat 64 (2*(j+1))+BitVec.ofNat 64 i)=
        s.mem.read8 (s.regs.read 10+BitVec.ofNat 64 (2*(j+1))+BitVec.ofNat 64 i) := by
      apply S.1.other
      simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.separateSource (j+1) (by omega) 0 (by omega) i hi
    have E : t.mem.read16 (s.regs.read 10+BitVec.ofNat 64 (2*(j+1))) =
        s.mem.read16 (s.regs.read 10+BitVec.ofNat 64 (2*(j+1))) := by
      unfold Memory.read16
      rw [B 0 (by decide),B 1 (by decide)]
    change (t.mem.read16 (s.regs.read 10+BitVec.ofNat 64 (2*(j+1)))).signExtend 64 =
      (BitVec.ofNat 16 (src (start+1+j)).val).signExtend 64
    rw [E,show start+1+j=start+(j+1) by omega]
    exact h.source (j+1) (by omega)
  · intro j hj
    rw [srcAddr]
    exact F.2.2.2.2.1 _ _ (h.sourceRead (j+1) (by omega))
  · intro j hj
    rw [xAddr]
    have E : t.mem.read32 (s.regs.read 11+BitVec.ofNat 64 (4*(j+1))) =
        s.mem.read32 (s.regs.read 11+BitVec.ofNat 64 (4*(j+1))) := by
      apply read32_preserved
      intro i hi
      apply S.1.other
      simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using h.separateX (j+1) (by omega) 0 (by omega) i hi
    rw [E]
    simpa [show start+(j+1)=start+1+j by omega] using h.coordX (j+1) (by omega)
  · intro j hj
    rw [xAddr]
    exact F.2.2.2.2.1 _ _ (h.coordRead (j+1) (by omega))
  · intro j hj
    rw [out0,F.2.2.2.2.2]
    exact h.outPair (j+1) (by omega)
  · intro j hj
    rw [outAddr j 8,F.2.2.2.2.2]
    exact h.outZ (j+1) (by omega)
  · intro j hj k hk i hi
    rw [srcAddr,out0]
    exact h.separateSource (j+1) (by omega) (k+1) (by omega) i hi
  · intro j hj k hk i hi
    rw [xAddr,out0]
    exact h.separateX (j+1) (by omega) (k+1) (by omega) i hi
  · intro j hj k hk
    rw [outAddr j (4*k)]
    rw [read32_preserved t.mem s.mem _ (fun i hi => by
      apply S.1.other
      rw [add_offsets,show fallbackOutBase s+BitVec.ofNat 64 (12*(j+1)+4*k+i)-fallbackOutBase s =
        BitVec.ofNat 64 (12*(j+1)+4*k+i) by bv_omega,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 12*(j+1)+4*k+i<2^64 by omega)]
      omega)]
    simpa [show start+(j+1)=start+1+j by omega] using h.pre (j+1) (by omega) k hk

/-- Admission for the counted fallback loop, with the original pixel values
and prepared coordinates stated at each reached head. -/
def FallbackAdmitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) : Nat → Nat → Arm64.State → Prop
  | _, 0, _ => True
  | start, n+1, s => ∃ hx : start < 2592,
      FallbackLoopHead s width height ⟨start,hx⟩ y (src start) m ∧
      s.regs.read 8 = BitVec.ofNat 64 (n+1) ∧
      FallbackAdmitted width height y m src (start+1) n (fallbackStep s)

/-- A single suffix entry establishes admission at every actually iterated head. -/
theorem fallback_suffix_admitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n ≤ width.val) (h : FallbackSuffix width height y m src start n s) :
    FallbackAdmitted width height y m src start n s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    have hx : start<2592 := by have := width.isLt; omega
    refine ⟨hx,fallback_suffix_head width height y m src start n s hx h,h.count,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      apply ih (start+1) (fallbackStep s) (by omega)
      exact fallback_suffix_next width height y m src start (n+1) s (by omega) (by omega) h

theorem fallback_exact_trace (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : FallbackAdmitted width height y m src start n s) :
    ExactTrace fallbackStep fallbackOutBase 3 n (fastFinalWord width height y m src start) s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hx,H,_,hn⟩ := h
    have F := (fallback_step s width height ⟨start,hx⟩ y (src start) m H).1
    refine ⟨⟨F.next,F.other,?_⟩,?_⟩
    · intro j hj
      unfold fastFinalWord
      rw [show j/3=0 by omega,Nat.add_zero,Nat.mod_eq_of_lt hj]
      exact F.outputs j hj
    · have he : (fun j => fastFinalWord width height y m src start (j+3)) =
          fastFinalWord width height y m src (start+1) := by
        funext j
        unfold fastFinalWord
        rw [show start+(j+3)/3=start+1+j/3 by omega,show (j+3)%3=j%3 by omega]
      rw [he]
      exact ih (start+1) (fallbackStep s) hn

theorem fallback_phase (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hsize : start+n ≤ width.val) (h : FallbackAdmitted width height y m src start n s) :
    ExactPhase fallbackOutBase 3 n (fastFinalWord width height y m src start) s
      (runN fallbackStep n s) :=
  exact_phase fallbackStep fallbackOutBase 3 n _ s (by have := width.isLt; omega)
    (fallback_exact_trace width height y m src start n s h)

theorem final_word_exact (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (hy : y.val < height.val) (j : Nat)
    (hj : j < 3*width.val) (_hw : width.val ≤ 2592) :
    rowWord width height y m src 0 j = fastFinalWord width height y m src 0 j := by
  have hx : j/3 < width.val := by omega
  have H := pixel_exact width height ⟨j/3, by omega⟩ y (src (j/3)) m hx hy
  unfold rowWord fastFinalWord
  simp only [Nat.zero_add]
  rw [H]

end StereoApprox.Canonical
