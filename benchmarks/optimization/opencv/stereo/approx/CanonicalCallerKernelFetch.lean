import CanonicalFastKernelFetch
import CanonicalCallerReturn

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def FastCallCode (s : State) : Prop :=
  ∀ j : Fin 6, s.mem.read32 (0x1028d28#64+BitVec.ofNat 64 (4*j.val)) =
    callerCallWords[j.val]'(by simp [callerCallWords]) ∧
    s.mem.canExec (0x1028d28#64+BitVec.ofNat 64 (4*j.val)) 4=true

private theorem caller_call_prefix_frame (s : State)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+80#64) 8=true) (j : Fin 6) :
    let t := execWords (callerCallWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by omega
  rcases J with J|J|J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩
  · exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64=_; bv_omega⟩
  · let a := execWords (callerCallWords.take 4) s
    have E : execWords (callerCallWords.take 5) s=execWords [0xf9402be8] a := rfl
    rw [E]
    have L : execWords [0xf9402be8] a =
        (a.writeReg64 (.gpr 8) (a.mem.read64 (a.sp+80#64))).advancePC := by
      change (if !a.spAligned then a.setStatus (.Exception "SP alignment fault") else
        if !(a.mem.canRead (a.sp+80#64) 8) then a.setStatus (.Exception "permission fault") else
        (a.writeReg64 (.gpr 8) (a.mem.read64 (a.sp+80#64))).advancePC)=_
      have A : a.spAligned=true := ha
      have H : a.mem.canRead (a.sp+80#64) 8=true := hr
      simp only [A,H,Bool.not_true,Bool.false_eq_true,ite_false]
    rw [L]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64+4#64=_; bv_omega⟩

theorem fast_caller_call_fetch (s : State) (pc : s.pc=0x1028d28)
    (hr : s.status=.Running) (code : FastCallCode s)
    (ha : s.spAligned=true) (hp : s.mem.canRead (s.sp+80#64) 8=true) :
    FetchTrace callerCallWords s := by
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 6 := ⟨j.val,by simpa [callerCallWords] using j.isLt⟩
  have F := caller_call_prefix_frame s ha hp k
  have D : ∀ k : Fin 6, (Arm64.decode (callerCallWords[k.val]'(by simp [callerCallWords]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,F.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (callerCallWords[k.val]'(by simp [callerCallWords])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · rw [F.2.2,pc]
    have A : ∀ k : Fin 6, (0x1028d28#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact A k
  · rw [F.1,F.2.2,pc]
    exact (code k).2
  · rw [F.1,F.2.2,pc]
    exact (code k).1

/-- From the measured pre-BLR caller state, fetch the call sequence, execute
the measured projection kernel and return to the original caller. -/
theorem fast_caller_kernel_reach (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running) (callCode : FastCallCode s)
    (kernelCode : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=fastKernelReturn width.val (execWords callerCallWords s)) s := by
  let a := execWords callerCallWords s
  have C := fast_caller_kernel_entry width height y src m s h
  have B := caller_kernel_call s h.pc h.aligned h.targetRead
  have A : FastKernelCode a := by intro j; rw [C.2.2]; exact kernelCode j
  have S : FastKernelSeparated width.val a := by
    intro j i hi
    rw [B.2.2.1]
    exact sep j i hi
  have R := fetched_trace callerCallWords s (fast_caller_call_fetch s h.pc hr callCode h.aligned h.targetRead)
  apply Core.Reach.trans R
  intro t ht
  subst t
  exact fast_kernel_hardware_reach width height y src m a C.1 hw
    (B.2.2.2.2.2.2.2.2.2.trans hr) A S

theorem fast_caller_kernel_hardware_exact (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (s : State)
    (h : FastCallerInputs width height y src m s) (hw : 0<width.val)
    (hr : s.status=.Running) (callCode : FastCallCode s)
    (kernelCode : FastKernelCode s) (sep : FastKernelSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t =>
        (∀ j<3*width.val, t.mem.read32 (s.regs.read 2+BitVec.ofNat 64 (4*j))=
          fastPreWord width height y m src 0 j) ∧
        (∀ p, 12*width.val≤(p-s.regs.read 2).toNat → t.mem.read8 p=s.mem.read8 p) ∧
        t.pc=0x1028d40 ∧ t.sp=s.sp ∧
        (∀ r : BitVec 5, 19≤r.toNat → r≠30 → t.regs.read r=s.regs.read r) ∧
        (∀ r : BitVec 5, r=13 ∨ r=14 → t.readVReg64 r=s.readVReg64 r) ∧
        Typed.MemMono s.mem t.mem) s := by
  apply Core.Reach.mono _ (fast_caller_kernel_reach width height y src m s h hw hr callCode kernelCode sep)
  intro t ht
  rw [ht]
  have A := fast_caller_return_exact width height y src m s h hw
  have B := fast_caller_return_frame width height y src m s h hw
  exact ⟨A.1,A.2.1,A.2.2,B.1,B.2.1,B.2.2.1,B.2.2.2⟩

#print axioms fast_caller_kernel_hardware_exact
#print axioms fast_caller_kernel_reach
end StereoApprox.Canonical
