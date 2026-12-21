import CanonicalFastReturn

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row

/-- Loaded executable words for the measured vector body before ST3. -/
def FastVectorBodyCode (s : Arm64.State) : Prop :=
  ∀ j : Fin 20, s.mem.read32 (0x105cc#64+BitVec.ofNat 64 (4*j.val)) =
    vector64Body[j.val]'(by simp [vector64Body]) ∧
    s.mem.canExec (0x105cc#64+BitVec.ofNat 64 (4*j.val)) 4=true

theorem fast_vector_body_fetch (s : Arm64.State)
    (pc : s.pc=0x105cc) (hr : s.status=.Running) (code : FastVectorBodyCode s)
    (hw : s.mem.canRead (s.regs.read 10) 16=true)
    (hx : s.mem.canRead (s.regs.read 11) 16=true) :
    FetchTrace vector64Body s := by
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 20 := ⟨j.val,by simpa [vector64Body] using j.isLt⟩
  let t := execWords (vector64Body.take j.val) s
  have F := vector64_body_prefix_frame s hw hx ⟨k.val,by have := k.isLt; omega⟩
  have P : t.pc=0x105cc#64+BitVec.ofNat 64 (4*k.val) := F.2.1.trans (by rw [pc]; rfl)
  have D : ∀ j : Fin 20, (Arm64.decode (vector64Body[j.val]'(by simp [vector64Body]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,F.2.2.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (vector64Body[k.val]'(by simp [vector64Body])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [P]
    have A : ∀ j : Fin 20, (0x105cc#64+BitVec.ofNat 64 (4*j.val)).toNat%4=0 := by decide
    exact A k
  · change t.mem.canExec t.pc 4=true
    rw [F.1,P]
    exact (code k).2
  · change t.mem.read32 t.pc=_
    rw [F.1,P]
    exact (code k).1

theorem fast_vector_body_reach (s : Arm64.State)
    (pc : s.pc=0x105cc) (hr : s.status=.Running) (code : FastVectorBodyCode s)
    (hw : s.mem.canRead (s.regs.read 10) 16=true)
    (hx : s.mem.canRead (s.regs.read 11) 16=true) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords vector64Body s) s :=
  fetched_trace _ _ (fast_vector_body_fetch s pc hr code hw hx)

end StereoApprox.Canonical
