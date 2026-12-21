import CanonicalCallerMode
import CanonicalReferenceControlFetch
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem mode_write64_frame (s : State) (p : BitVec 64)
    (h : 8≤(p-(s.sp+88#64)).toNat) :
    (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).read8 p=s.mem.read8 p := by
  open NoCompiler.ISA.AArch64.Rel in
  change view (s.mem.write64 (s.sp+88#64) (s.regs.read 2)) p=view s.mem p
  rw [NoCompiler.ISA.AArch64.Rel.view_write64,NoCompiler.writeLE_other]
  exact h

private theorem mode_memory_mono (s : State) :
    Typed.MemMono s.mem (callerModeMemory s) := by
  unfold callerModeMemory Memory.write128
  exact Typed.MemMono.trans
    (Typed.memMono_writeSized s.mem .X64 (s.sp+88#64) (s.regs.read 2))
    (Typed.MemMono.trans
      (Typed.memMono_writeSized _ .X64 _ _)
      (Typed.memMono_writeSized _ .X64 _ _))

def CallerModeCodeSeparated (s : State) : Prop :=
  ∀ j : Fin 4, ∀ i<4,
    let p := 0x1028ce8#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i
    8≤(p-(s.sp+88#64)).toNat ∧ 16≤(p-(s.sp+128#64)).toNat

private theorem mode_code_transport (s : State) (m : Memory)
    (code : ReferenceSliceCode s 0x1028ce8 callerModeWords)
    (sep : CallerModeCodeSeparated s)
    (M : Typed.MemMono s.mem m)
    (F : ∀ p, 8≤(p-(s.sp+88#64)).toNat → 16≤(p-(s.sp+128#64)).toNat → m.read8 p=s.mem.read8 p) :
    ReferenceSliceCode (s.setMem m) 0x1028ce8 callerModeWords := by
  intro j
  let p := 0x1028ce8#64+BitVec.ofNat 64 (4*j.val)
  let k : Fin 4 := ⟨j.val,by simpa [callerModeWords] using j.isLt⟩
  have R := read32_preserved m s.mem p (fun i hi => F (p+BitVec.ofNat 64 i) (sep k i hi).1 (sep k i hi).2)
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=m) M.1 p 4
  exact ⟨R.trans (code j).1,X.trans (code j).2⟩

private theorem mode_prefix_frame (s : State) (ha : s.spAligned=true)
    (h0 : s.mem.canWrite (s.sp+88#64) 8=true)
    (h1 : s.mem.canWrite (s.sp+128#64) 16=true) (j : Fin 4) :
    let t := execWords (callerModeWords.take j.val) s
    (t.mem=s.mem ∨ t.mem=s.mem.write64 (s.sp+88#64) (s.regs.read 2) ∨
      t.mem=callerModeMemory s) ∧ t.status=s.status ∧
    t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := execWords [0x71000b5f] s
  let b := (a.setMem (a.mem.write64 (a.sp+88#64) (a.regs.read 2))).advancePC
  have A : execWords [0xf9002fe2] a=b := caller_mode_store_out a ha h0
  have H : b.mem.canWrite (b.sp+128#64) 16=true := by
    change (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).canWrite (s.sp+128#64) 16=true
    rw [show (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).canWrite (s.sp+128#64) 16 = s.mem.canWrite (s.sp+128#64) 16 from
      Lowering.canWrite_after_store s.mem .X64 (s.sp+88#64) (s.regs.read 2) (s.sp+128#64) 16]
    exact h1
  let c := (b.setMem (callerModeMemory s)).advancePC
  have BM : b.mem=s.mem.write64 (s.sp+88#64) (s.regs.read 2) := rfl
  have BS : b.sp=s.sp := rfl
  have BV : b.readVReg128 0=s.readVReg128 0 := rfl
  have E0 : b.mem.write128 (b.sp+128#64) (b.readVReg128 0)=callerModeMemory s :=
    (congrArg (fun m : Memory => m.write128 (b.sp+128#64) (b.readVReg128 0)) BM).trans
      ((congrArg (fun p : BitVec 64 => (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).write128 (p+128#64) (b.readVReg128 0)) BS).trans
        (congrArg (fun v : BitVec 128 => (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).write128 (s.sp+128#64) v) BV))
  have B : execWords [0x3d8023e0] b=c :=
    (caller_mode_store_y b ha H).trans (congrArg (fun m : Memory => (b.setMem m).advancePC) E0)
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨Or.inl rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · exact ⟨Or.inl rfl,rfl,rfl⟩
  · have E : execWords (callerModeWords.take 2) s=execWords [0xf9002fe2] a := rfl
    rw [E,A]
    exact ⟨Or.inr (Or.inl rfl),rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · have E : execWords (callerModeWords.take 3) s=execWords [0x3d8023e0] (execWords [0xf9002fe2] a) := rfl
    rw [E,A,B]
    have CM : c.mem=callerModeMemory s := rfl
    have CS : c.status=s.status := rfl
    have CP : c.pc=s.pc+BitVec.ofNat 64 (4*3) := by
      change s.pc+4#64+4#64+4#64=_
      bv_omega
    exact ⟨Or.inr (Or.inr CM),CS,CP⟩

theorem caller_mode_reach (s : State) (pc : s.pc=0x1028ce8)
    (hr : s.status=.Running) (ha : s.spAligned=true)
    (h0 : s.mem.canWrite (s.sp+88#64) 8=true)
    (h1 : s.mem.canWrite (s.sp+128#64) 16=true)
    (code : ReferenceSliceCode s 0x1028ce8 callerModeWords)
    (sep : CallerModeCodeSeparated s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerModeWords s) s := by
  let m := s.mem.write64 (s.sp+88#64) (s.regs.read 2)
  have AC := mode_code_transport s m code sep
    (Typed.memMono_writeSized s.mem .X64 (s.sp+88#64) (s.regs.read 2))
    (fun p h _ => mode_write64_frame s p h)
  have BC := mode_code_transport s (callerModeMemory s) code sep
    (mode_memory_mono s) (callerModeMemory_frame s)
  apply fetched_trace
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 4 := ⟨j.val,by simpa [callerModeWords] using j.isLt⟩
  let t := execWords (callerModeWords.take j.val) s
  have F := mode_prefix_frame s ha h0 h1 k
  have P : t.pc=0x1028ce8#64+BitVec.ofNat 64 (4*k.val) := F.2.2.trans
    (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*k.val)) pc)
  have D : ∀ k : Fin 4, (Arm64.decode (callerModeWords[k.val]'(by simp [callerModeWords]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,F.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (callerModeWords[k.val]'(by simp [callerModeWords])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [P]
    have Q : ∀ k : Fin 4, (0x1028ce8#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact Q k
  · change t.mem.canExec t.pc 4=true
    rw [P]
    rcases F.1 with E|E|E
    · rw [E]; exact (code j).2
    · rw [E]; exact (AC j).2
    · rw [E]; exact (BC j).2
  · change t.mem.read32 t.pc=_
    rw [P]
    rcases F.1 with E|E|E
    · rw [E]; exact (code j).1
    · rw [E]; exact (AC j).1
    · rw [E]; exact (BC j).1

#print axioms caller_mode_reach
end StereoApprox.Canonical
