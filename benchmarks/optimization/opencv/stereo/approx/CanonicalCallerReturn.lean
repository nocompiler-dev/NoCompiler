import CanonicalFastReturn
import CanonicalCallerCall

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Actual specialized caller contract immediately before BLR. -/
structure FastCallerInputs (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State) : Prop where
  pc : s.pc=0x1028d28
  aligned : s.spAligned=true
  targetRead : s.mem.canRead (s.sp+80#64) 8=true
  target : s.mem.read64 (s.sp+80#64)=0x10590#64
  count : (s.regs.read 3).truncate 32=BitVec.ofNat 32 width.val
  y : s.readVReg32 0=axis32 height.val y.val
  x : ∀ j<width.val, s.mem.read32 (s.regs.read 19+BitVec.ofNat 64 (4*j))=axis32 width.val j
  w : ∀ j<width.val, s.mem.read32 (s.regs.read 23+BitVec.ofNat 64 (4*j))=
    fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)
  rx : ∀ j<width.val/4, s.mem.canRead (s.regs.read 19+BitVec.ofNat 64 (16*j)) 16=true
  rw : ∀ j<width.val/4, s.mem.canRead (s.regs.read 23+BitVec.ofNat 64 (16*j)) 16=true
  out : ∀ j<width.val/4, s.mem.canWrite (s.regs.read 2+BitVec.ofNat 64 (48*j)) 48=true
  scalarReadX : ∀ j<width.val, s.mem.canRead (s.regs.read 19+BitVec.ofNat 64 (4*j)) 4=true
  scalarReadW : ∀ j<width.val, s.mem.canRead (s.regs.read 23+BitVec.ofNat 64 (4*j)) 4=true
  scalarOutPair : ∀ j<width.val, s.mem.canWrite (s.regs.read 2+BitVec.ofNat 64 (12*j)) 8=true
  scalarOutZ : ∀ j<width.val, s.mem.canWrite (s.regs.read 2+BitVec.ofNat 64 (12*j+8)) 4=true
  separate : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val, ∀ k<width.val, ∀ i<4,
    12 ≤ (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-
      (s.regs.read 2+BitVec.ofNat 64 (12*k))).toNat
  vectorSeparate : ∀ r : BitVec 5, r=19 ∨ r=23 → ∀ j<width.val/4, ∀ k<width.val/4, ∀ i<16,
    48 ≤ (s.regs.read r+BitVec.ofNat 64 (16*j)+BitVec.ofNat 64 i-
      (s.regs.read 2+BitVec.ofNat 64 (48*k))).toNat

/-- The measured indirect call supplies the complete kernel ABI contract
and the original caller return PC. -/
theorem fast_caller_kernel_entry (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastCallerInputs width height y src m s) :
    let a := execWords callerCallWords s
    FastKernelEntry width height y src m a ∧ a.regs.read 30=0x1028d40#64 ∧ a.mem=s.mem := by
  have C := caller_kernel_call s h.pc h.aligned h.targetRead
  obtain ⟨r0,r1,r2,r3,v0,v1,pc,lr,mem,status⟩ := C
  dsimp only
  refine ⟨?_,lr,mem⟩
  constructor
  · exact pc.trans h.target
  · rw [r3]; exact h.count
  · rw [v0]; exact h.y
  · exact v1
  · rw [mem,r0]; exact h.x
  · rw [mem,r1]; exact h.w
  · rw [mem,r0]; exact h.rx
  · rw [mem,r1]; exact h.rw
  · rw [mem,r2]; exact h.out
  · rw [mem,r0]; exact h.scalarReadX
  · rw [mem,r1]; exact h.scalarReadW
  · rw [mem,r2]; exact h.scalarOutPair
  · rw [mem,r2]; exact h.scalarOutZ
  · intro r hr j hj k hk i hi
    rcases hr with rfl|rfl
    · rw [r0,r2]; exact h.separate 19 (by decide) j hj k hk i hi
    · rw [r1,r2]; exact h.separate 23 (by decide) j hj k hk i hi
  · intro r hr j hj k hk i hi
    rcases hr with rfl|rfl
    · rw [r0,r2]; exact h.vectorSeparate 19 (by decide) j hj k hk i hi
    · rw [r1,r2]; exact h.vectorSeparate 23 (by decide) j hj k hk i hi

/-- Complete measured indirect call and return, with the expected pre-
fallback XYZ words and an unchanged outside-output byte frame. -/
theorem fast_caller_return_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val) :
    let t := fastKernelReturn width.val (execWords callerCallWords s)
    (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
      fastPreWord width height y m src 0 j) ∧
    (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x1028d40#64 := by
  let a := execWords callerCallWords s
  have C := fast_caller_kernel_entry width height y src m s h
  have H := fast_kernel_return_exact width height y src m a C.1 hw
  have B := caller_kernel_call s h.pc h.aligned h.targetRead
  have base : a.regs.read 2=s.regs.read 2 := B.2.2.1
  refine ⟨?_,?_,H.2.2.1.trans C.2.1⟩
  · intro j hj; rw [←base]; exact H.1 j hj
  · intro p hp
    exact (H.2.1 p (by rw [base]; exact hp)).trans (congrArg (fun m => m.read8 p) C.2.2)

/-- ABI and memory permission frame from the real caller before BLR to its
return PC, independent of the values produced by the projection kernel. -/
theorem fast_caller_return_frame (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : Arm64.State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val) :
    let t := fastKernelReturn width.val (execWords callerCallWords s)
    t.sp=s.sp ∧
    (∀ r : BitVec 5, 19≤r.toNat → r≠30 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=13 ∨ r=14 → t.readVReg64 r=s.readVReg64 r) ∧
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem := by
  let a := execWords callerCallWords s
  have C := fast_caller_kernel_entry width height y src m s h
  have F := caller_kernel_call_frame s h.aligned h.targetRead
  have K := fast_kernel_return_exact width height y src m a C.1 hw
  refine ⟨(fast_kernel_return_sp width.val a).trans F.1,?_,?_,?_⟩
  · intro r hr h30; exact (K.2.2.2 r hr).trans (F.2.1 r hr h30)
  · intro r hr
    exact (fast_kernel_return_fallback_live width height y src m a C.1 hw r hr).trans (F.2.2 r hr)
  · have M := fast_kernel_return_mono width height y src m a C.1 hw
    have A : NoCompiler.ISA.AArch64.Typed.MemMono s.mem a.mem := by
      rw [C.2.2]; exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
    exact A.trans M

end StereoApprox.Canonical
