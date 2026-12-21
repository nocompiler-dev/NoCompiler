import CanonicalCallerAdvance
import CanonicalCallerReplace

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def fallbackBodyOrSkip (s : Arm64.State) : Arm64.State :=
  let t := callerDispatch s
  if t.pc=0x1028ee4 then execWords callerFallbackWords t else t

def fallbackStep (s : Arm64.State) : Arm64.State :=
  execWords fallbackAdvanceWords (fallbackBodyOrSkip s)

def fastFinalWord (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start j : Nat) : BitVec 32 :=
  let x := start+j/3
  let p := fastPixel width.val height.val x y.val (BitVec.ofNat 16 (src x).val) (BitVec.ofNat 16 m.val)
  if j%3=0 then p.1 else if j%3=1 then p.2.1 else p.2.2

private theorem disparity_eq (d m : Fin 65536) :
    BitVec.ofNat 16 d.val=BitVec.ofNat 16 m.val ↔ d=m := by
  constructor
  · intro e
    apply Fin.ext
    have H := congrArg BitVec.toNat e
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt m.isLt] using H
  · intro h; subst m; rfl

theorem rejected_pixel (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536)
    (h : ¬admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) :
    fallbackResult width height x y d m =
      fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  unfold fastPixel fallbackResult
  rw [ite_eq_right h]
  simp only [disparity_eq]
  
theorem admitted_pixel (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536)
    (h : admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) :
    fastPrePixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) =
      fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) := by
  unfold fastPrePixel fastPreW fastPixel
  rw [ite_eq_left h,ite_eq_left h]

/-- The fallback loop head has the original input, its prepared X and Y,
the common minimum and current pre-kernel result, plus valid permissions. -/
structure FallbackLoopInputs (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) : Prop where
  pc : s.pc=0x1028f40
  src : s.mem.readSized .H16 true (s.regs.read 10)=(BitVec.ofNat 16 d.val).signExtend 64
  readSrc : s.mem.canRead (s.regs.read 10) 2=true
  cap : s.readVReg64 13=0x3fe4000000000000
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  min : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  coordY : s.readVReg64 1=evalFpCvt32To64 (axis32 height.val y.val)
  coordX : s.mem.read32 (s.regs.read 11)=axis32 width.val x.val
  hr : s.mem.canRead (s.regs.read 11) 4=true
  ho0 : s.mem.canWrite (fallbackOutBase s) 8=true
  ho1 : s.mem.canWrite (s.regs.read 9) 4=true

structure FallbackLoopHead (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) : Prop extends FallbackLoopInputs s width height x y d m where
  pre : let p := fastPrePixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
    s.mem.read32 (fallbackOutBase s)=p.1 ∧
    s.mem.read32 (fallbackOutBase s+4#64)=p.2.1 ∧
    s.mem.read32 (fallbackOutBase s+8#64)=p.2.2

private theorem truncate_signed (v : BitVec 16) : ((v.signExtend 32).zeroExtend 64).truncate 16=v := by bv_decide

private theorem fallback_dispatch_head (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackLoopHead s width height x y d m) :
    FallbackHead (callerDispatch s) width height x y d m := by
  have D := caller_dispatch s d m h.pc h.readSrc h.src h.min
  have regs := D.2.2.2.2.2.1
  have vregs := D.2.2.2.2.2.2
  have mem := D.2.2.2.1
  have base : fallbackOutBase (callerDispatch s)=fallbackOutBase s := by
    unfold fallbackOutBase
    rw [regs 9 (by decide) (by decide) (by decide)]
  constructor
  · rw [D.2.1]
    exact truncate_signed _
  · rw [vregs 13 (by decide)]; exact h.cap
  · rw [vregs 14 (by decide)]; exact h.one
  · rw [regs 21 (by decide) (by decide) (by decide)]; exact h.z
  · rw [regs 25 (by decide) (by decide) (by decide)]; exact h.sentinel
  · rw [vregs 0 (by decide)]; exact h.min
  · rw [vregs 1 (by decide)]; exact h.coordY
  · rw [mem,regs 11 (by decide) (by decide) (by decide)]; exact h.coordX
  · rw [mem,regs 11 (by decide) (by decide) (by decide)]; exact h.hr
  · rw [mem,base]; exact h.ho0
  · rw [mem,regs 9 (by decide) (by decide) (by decide)]; exact h.ho1

private theorem fallback_body_or_skip_cut (s a : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackLoopHead s width height x y d m)
    (pcDispatch : a.pc = (if admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
      then 0x1028f30 else 0x1028ee4))
    (regs : ∀ r : BitVec 5, r≠10 → r≠12 → r≠13 → a.regs.read r=s.regs.read r)
    (mem : a.mem=s.mem) (hd : FallbackHead a width height x y d m) :
    let t := if a.pc=0x1028ee4 then execWords callerFallbackWords a else a
    fallbackOutcome s t (fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) ∧
    t.regs.read 9=s.regs.read 9 ∧ t.regs.read 11=s.regs.read 11 ∧ t.regs.read 8=s.regs.read 8 ∧ t.pc=0x1028f30 := by
  have base : fallbackOutBase a=fallbackOutBase s := by
    unfold fallbackOutBase
    rw [regs 9 (by decide) (by decide) (by decide)]
  dsimp only
  by_cases H : admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
  · have pc : a.pc=0x1028f30 := pcDispatch.trans (ite_eq_left H)
    rw [pc,ite_eq_right (by decide)]
    refine ⟨?_,regs 9 (by decide) (by decide) (by decide),regs 11 (by decide) (by decide) (by decide),
      regs 8 (by decide) (by decide) (by decide),pc⟩
    unfold fallbackOutcome
    rw [mem,←admitted_pixel width height x y d m H]
    exact ⟨h.pre.1,h.pre.2.1,h.pre.2.2,fun _ _ => rfl⟩
  · have pc : a.pc=0x1028ee4 := pcDispatch.trans (ite_eq_right H)
    rw [pc,ite_eq_left rfl]
    have B := fallback_replacement_exact a width height x y d m hd
    have F := fallback_body_frame a width height x y d m hd
    unfold fallbackOutcome at B
    rw [base,mem,rejected_pixel width height x y d m H] at B
    refine ⟨B,?_,?_,?_,?_⟩
    · exact (F.1 9 (by decide) (by decide)).trans (regs 9 (by decide) (by decide) (by decide))
    · exact (F.1 11 (by decide) (by decide)).trans (regs 11 (by decide) (by decide) (by decide))
    · exact (F.1 8 (by decide) (by decide)).trans (regs 8 (by decide) (by decide) (by decide))
    · rw [F.2,pc]; decide

theorem fallback_body_or_skip (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackLoopHead s width height x y d m) :
    let t := fallbackBodyOrSkip s
    fallbackOutcome s t (fastPixel width.val height.val x.val y.val (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) ∧
    t.regs.read 9=s.regs.read 9 ∧ t.regs.read 11=s.regs.read 11 ∧ t.regs.read 8=s.regs.read 8 ∧ t.pc=0x1028f30 := by
  have D := caller_dispatch s d m h.pc h.readSrc h.src h.min
  exact fallback_body_or_skip_cut s (callerDispatch s) width height x y d m h D.1
    D.2.2.2.2.2.1 D.2.2.2.1 (fallback_dispatch_head s width height x y d m h)

end StereoApprox.Canonical
