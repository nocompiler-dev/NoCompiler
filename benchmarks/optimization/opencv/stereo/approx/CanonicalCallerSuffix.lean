import CanonicalCallerFallbackSetup
import CanonicalCallerTrace

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Readable data and live constants at kernel return, before the actual
fallback setup. The source and output bases are obtained from caller slots. -/
structure FallbackInitialData (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State) : Prop where
  setup : CallerFallbackSetupMemory s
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

structure FallbackReturnInputs (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : Arm64.State) extends FallbackInitialData width height y m src s where
  pc : s.pc=0x1028d40#64

/-- Kernel output is separated from every read by the post-return setup and
fallback. The stack interval covers the four measured caller slots. -/
structure FallbackProtected (width : Fin 2593) (s : Arm64.State) : Prop where
  out : s.mem.read64 (s.sp+88#64)=s.regs.read 2
  stack : ∀ i<56, 12*width.val≤(s.sp+88#64+BitVec.ofNat 64 i-s.regs.read 2).toNat
  minimum : ∀ i<8, 12*width.val≤(s.regs.read 29+(-56#64)+BitVec.ofNat 64 i-s.regs.read 2).toNat
  widthField : ∀ i<4, 12*width.val≤(s.regs.read 22+12#64+BitVec.ofNat 64 i-s.regs.read 2).toNat
  source : ∀ j<width.val, ∀ i<2, 12*width.val≤(s.mem.read64 (s.sp+120#64)+
    s.mem.read64 (s.sp+112#64)*s.regs.read 28+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-s.regs.read 2).toNat
  coord : ∀ j<width.val, ∀ i<4,
    12*width.val≤(s.regs.read 19+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-s.regs.read 2).toNat

private theorem fallback_read16_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<2, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read16 p=b.read16 p := by
  unfold Memory.read16
  rw [h 0 (by decide),h 1 (by decide)]

private theorem fallback_read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

private theorem fallback_read128_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<16, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read128 p=b.read128 p := by
  unfold Memory.read128
  rw [fallback_read64_frame a b p (by intro i hi; exact h i (by omega))]
  rw [fallback_read64_frame a b (p+8#64) (by
    intro i hi
    rw [show 8#64=BitVec.ofNat 64 8 by rfl,add_offsets]
    exact h (8+i) (by omega))]

/-- A return state with a verified callee frame and output-only writes
inherits the initial fallback data. -/
theorem fallback_return_data_frame (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s t : Arm64.State)
    (H : FallbackInitialData width height y m src s) (P : FallbackProtected width s)
    (pc : t.pc=0x1028d40#64) (sp : t.sp=s.sp)
    (regs : ∀ r : BitVec 5, 19≤r.toNat → r≠30 → t.regs.read r=s.regs.read r)
    (simd : ∀ r : BitVec 5, r=13 ∨ r=14 → t.readVReg64 r=s.readVReg64 r)
    (mono : NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem)
    (frame : ∀ p, 12*width.val≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) :
    FallbackReturnInputs width height y m src t ∧ t.mem.read64 (t.sp+88#64)=s.regs.read 2 := by
  have stack (off bytes : Nat) (hs : 88≤off) (he : off+bytes≤144) :
      ∀ i<bytes, t.mem.read8 (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i)=
        s.mem.read8 (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
    intro i hi
    apply frame
    have E : s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i=
        s.sp+88#64+BitVec.ofNat 64 (off-88+i) := by
      rw [show 88#64=BitVec.ofNat 64 88 by rfl,add_offsets,add_offsets,
        show off+i=88+(off-88+i) by omega]
    rw [E]
    exact P.stack (off-88+i) (by omega)
  have stack64 (off : Nat) (hs : 88≤off) (he : off+8≤144) :
      t.mem.read64 (t.sp+BitVec.ofNat 64 off)=s.mem.read64 (s.sp+BitVec.ofNat 64 off) := by
    rw [sp]
    exact fallback_read64_frame _ _ _ (stack off 8 hs he)
  have out : t.mem.read64 (t.sp+88#64)=s.mem.read64 (s.sp+88#64) := stack64 88 (by decide) (by decide)
  have step : t.mem.read64 (t.sp+112#64)=s.mem.read64 (s.sp+112#64) := stack64 112 (by decide) (by decide)
  have srcBase : t.mem.read64 (t.sp+120#64)=s.mem.read64 (s.sp+120#64) := stack64 120 (by decide) (by decide)
  have coordY : t.mem.read128 (t.sp+128#64)=s.mem.read128 (s.sp+128#64) := by
    rw [sp]; exact fallback_read128_frame _ _ _ (stack 128 16 (by decide) (by decide))
  have min : t.mem.read64 (t.regs.read 29+(-56#64))=s.mem.read64 (s.regs.read 29+(-56#64)) := by
    rw [regs 29 (by decide) (by decide)]
    exact fallback_read64_frame _ _ _ (fun i hi => frame _ (P.minimum i hi))
  have count : t.mem.read32 (t.regs.read 22+12#64)=s.mem.read32 (s.regs.read 22+12#64) := by
    rw [regs 22 (by decide) (by decide)]
    exact read32_preserved _ _ _ (fun i hi => frame _ (P.widthField i hi))
  have sourceAddr (j : Nat) :
      t.mem.read64 (t.sp+120#64)+t.mem.read64 (t.sp+112#64)*t.regs.read 28+BitVec.ofNat 64 (2*j)=
      s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28+BitVec.ofNat 64 (2*j) := by
    rw [srcBase,step,regs 28 (by decide) (by decide)]
  refine ⟨⟨?_,pc⟩,out.trans P.out⟩
  constructor
  · constructor
    · unfold State.spAligned; rw [sp]; exact H.setup.aligned
    · rw [regs 22 (by decide) (by decide)]; exact reference_mem_read_mono mono _ _ H.setup.widthRead
    · rw [regs 29 (by decide) (by decide)]; exact reference_mem_read_mono mono _ _ H.setup.minRead
    · rw [sp]; exact reference_mem_read_mono mono _ _ H.setup.yRead
    · rw [sp]; exact reference_mem_read_mono mono _ _ H.setup.outRead
    · rw [sp]; exact reference_mem_read_mono mono _ _ H.setup.sourceStepRead
    · rw [sp]; exact reference_mem_read_mono mono _ _ H.setup.sourceBaseRead
  · rw [count]; exact H.count
  · rw [count]; exact H.positive
  · rw [simd 13 (by decide)]; exact H.cap
  · rw [simd 14 (by decide)]; exact H.one
  · rw [regs 21 (by decide) (by decide)]; exact H.z
  · rw [regs 25 (by decide) (by decide)]; exact H.sentinel
  · rw [min]; exact H.min
  · rw [coordY]; exact H.coordY
  · intro j hj
    rw [sourceAddr]
    change (t.mem.read16 _).signExtend 64=_
    rw [fallback_read16_frame _ _ _ (fun i hi => frame _ (P.source j hj i hi))]
    exact H.source j hj
  · intro j hj; rw [sourceAddr]; exact reference_mem_read_mono mono _ _ (H.sourceRead j hj)
  · intro j hj
    rw [regs 19 (by decide) (by decide),read32_preserved _ _ _ (fun i hi => frame _ (P.coord j hj i hi))]
    exact H.coordX j hj
  · intro j hj; rw [regs 19 (by decide) (by decide)]; exact reference_mem_read_mono mono _ _ (H.coordRead j hj)
  · intro j hj; rw [out,reference_mem_write_mono mono]; exact H.outPair j hj
  · intro j hj; rw [out,reference_mem_write_mono mono]; exact H.outZ j hj
  · intro j hj k hk i hi; rw [sourceAddr,out]; exact H.separateSource j hj k hk i hi
  · intro j hj k hk i hi; rw [regs 19 (by decide) (by decide),out]; exact H.separateX j hj k hk i hi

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

/-- Complete specialized row from the single pre-BLR caller state, deriving
all fallback input and output contracts through the measured kernel return. -/
theorem fast_caller_row_from_entry (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val)
    (H : FallbackInitialData width height y m src s) (P : FallbackProtected width s) :
    let f := runN fallbackStep width.val (callerFallbackEntry
      (fastKernelReturn width.val (execWords callerCallWords s)))
    (∀ j<3*width.val, f.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastFinalWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → f.mem.read8 p=s.mem.read8 p) ∧
    f.pc=0x1028b64#64 := by
  let t := fastKernelReturn width.val (execWords callerCallWords s)
  have F := fast_caller_return_frame width height y src m s h hw
  have E := fast_caller_return_exact width height y src m s h hw
  have R := fallback_return_data_frame width height y m src s t H P
    E.2.2 F.1 F.2.1 F.2.2.1 F.2.2.2 E.2.1
  exact fast_caller_fallback_exact width height y src m s h hw R.1 R.2

end StereoApprox.Canonical
