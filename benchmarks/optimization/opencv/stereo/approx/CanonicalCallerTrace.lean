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

/-- Admission for the counted fallback loop, with the original pixel values
and prepared coordinates stated at each reached head. -/
def FallbackAdmitted (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) : Nat → Nat → Arm64.State → Prop
  | _, 0, _ => True
  | start, n+1, s => ∃ hx : start < 2592,
      FallbackLoopHead s width height ⟨start,hx⟩ y (src start) m ∧
      s.regs.read 8 = BitVec.ofNat 64 (n+1) ∧
      FallbackAdmitted width height y m src (start+1) n (fallbackStep s)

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
