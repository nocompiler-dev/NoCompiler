import CanonicalCallerFallbackSetup
import CanonicalCallerTrace

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Readable data and live constants at kernel return, before the actual
fallback setup. The source and output bases are obtained from caller slots. -/
structure FallbackReturnInputs (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State) : Prop where
  setup : CallerFallbackSetupMemory s
  pc : s.pc=0x1028d40#64
  count : s.mem.read32 (s.regs.read 22+12#64)=BitVec.ofNat 32 width.val
  positive : (s.mem.read32 (s.regs.read 22+12#64)).slt 1#32=false
  cap : s.readVReg64 13=0x3fe4000000000000
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  min : s.mem.read64 (s.regs.read 29+(-56#64))=signedDisparity64 (BitVec.ofNat 16 m.val)
  coordY : (s.mem.read128 (s.sp+128#64)).truncate 32=axis32 height.val y.val
  source : ∀ j<width.val, s.mem.readSized .H16 true
    (s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28+BitVec.ofNat 64 (2*j))=
    (BitVec.ofNat 16 (src j).val).signExtend 64
  sourceRead : ∀ j<width.val, s.mem.canRead
    (s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28+BitVec.ofNat 64 (2*j)) 2=true
  coordX : ∀ j<width.val, s.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j
  coordRead : ∀ j<width.val, s.mem.canRead (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true
  outPair : ∀ j<width.val, s.mem.canWrite (s.mem.read64 (s.sp+88#64)+BitVec.ofNat 64 (12*j)) 8=true
  outZ : ∀ j<width.val, s.mem.canWrite (s.mem.read64 (s.sp+88#64)+BitVec.ofNat 64 (12*j+8)) 4=true
  separateSource : ∀ j<width.val, ∀ k<width.val, ∀ i<2,
    12 ≤ (s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28+
      BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (s.mem.read64 (s.sp+88#64)+BitVec.ofNat 64 (12*k))).toNat
  separateX : ∀ j<width.val, ∀ k<width.val, ∀ i<4,
    12 ≤ (s.regs.read 19+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (s.mem.read64 (s.sp+88#64)+BitVec.ofNat 64 (12*k))).toNat

/-- The measured post-RET setup derives the complete fallback loop input
contract without assuming any reached fallback head. -/
theorem fallback_suffix_from_return (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State)
    (H : FallbackReturnInputs width height y m src s) :
    FallbackSuffixInputs width height y m src 0 width.val (callerFallbackEntry s) := by
  let t := callerFallbackEntry s
  have F := caller_fallback_entry_effect s H.pc H.positive H.setup
  obtain ⟨pc,count,r9,r10,r11,v0,v1,mem,sp,regs,simd⟩ := F
  have base : fallbackOutBase t=s.mem.read64 (s.sp+88#64) := by
    unfold fallbackOutBase
    rw [r9]
    bv_omega
  constructor
  · exact pc
  · rw [count,H.count]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show width.val<2^32 by have := width.isLt; omega),
      Nat.mod_eq_of_lt (show width.val<2^64 by have := width.isLt; omega)]
  · rw [simd 13 (by decide) (by decide)]; exact H.cap
  · rw [simd 14 (by decide) (by decide)]; exact H.one
  · rw [regs 21 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact H.z
  · rw [regs 25 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact H.sentinel
  · rw [v0]; exact H.min
  · rw [v1,H.coordY]
  · rw [mem,r10]; simpa only [Nat.zero_add] using H.source
  · rw [mem,r10]; exact H.sourceRead
  · rw [mem,r11]; simpa only [Nat.zero_add] using H.coordX
  · rw [mem,r11]; exact H.coordRead
  · rw [mem,base]; exact H.outPair
  · rw [mem,base]; exact H.outZ
  · rw [r10,base]; exact H.separateSource
  · rw [r11,base]; exact H.separateX

/-- The last measured fallback iteration takes the actual row-exit branch. -/
theorem fallback_phase_exit (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (hn : 0<n) (h : FallbackAdmitted width height y m src start n s) :
    (runN fallbackStep n s).pc=0x1028b64#64 := by
  induction n generalizing start s with
  | zero => omega
  | succ n ih =>
    obtain ⟨hx,H,count,tail⟩ := h
    by_cases hz : n=0
    · subst n
      have F := fallback_step s width height ⟨start,hx⟩ y (src start) m H
      change (fallbackStep s).pc=_
      rw [F.2.2,count]
      rfl
    · exact ih (start+1) (fallbackStep s) (by omega) tail

/-- The actual BLR/RET, fallback setup and counted fallback produce the final
XYZ words, given the return-state memory/constant contract. -/
theorem fast_caller_fallback_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val)
    (R : FallbackReturnInputs width height y m src
      (fastKernelReturn width.val (execWords callerCallWords s)))
    (out : (fastKernelReturn width.val (execWords callerCallWords s)).mem.read64
      ((fastKernelReturn width.val (execWords callerCallWords s)).sp+88#64)=s.regs.read 2) :
    let f := runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords s)))
    (∀ j<3*width.val, f.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastFinalWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x1028b64#64 := by
  let r := fastKernelReturn width.val (execWords callerCallWords s)
  let b := callerFallbackEntry r
  have F := fast_caller_return_exact width height y src m s h hw
  have I := fallback_suffix_from_return width height y m src r R
  have E := caller_fallback_entry_effect r R.pc R.positive R.setup
  have base : fallbackOutBase b=s.regs.read 2 := by
    unfold fallbackOutBase
    rw [E.2.2.1,out]
    bv_omega
  have mem : b.mem=r.mem := E.2.2.2.2.2.2.2.1
  have H : FallbackSuffix width height y m src 0 width.val b := by
    refine ⟨I,?_⟩
    intro j hj k hk
    rw [base,mem,show 12*j+4*k=4*(3*j+k) by omega,F.1 (3*j+k) (by omega)]
    unfold fastPreWord
    rw [show (3*j+k)/3=j by omega,show (3*j+k)%3=k by omega]
  have A := fallback_suffix_admitted width height y m src 0 width.val b (by omega) H
  have P := fallback_phase width height y m src 0 width.val b (by omega) A
  refine ⟨?_,?_,fallback_phase_exit width height y m src 0 width.val b hw A⟩
  · intro j hj; rw [←base]; exact P.outputs j (by omega)
  · intro p hp
    exact (P.other p (by rw [base]; omega)).trans
      ((congrArg (fun m => m.read8 p) mem).trans (F.2.1 p hp))

end StereoApprox.Canonical
