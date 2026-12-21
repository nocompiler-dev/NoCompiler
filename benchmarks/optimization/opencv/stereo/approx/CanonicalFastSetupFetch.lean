import CanonicalFastFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The full measured FP64 symbol is mapped at its linked address. -/
def FastKernelCode (s : State) : Prop :=
  ∀ j : Fin 62, s.mem.read32 (0x10590#64+BitVec.ofNat 64 (4*j.val)) =
    row64Words[j.val]'(by simp [row64Words]) ∧
    s.mem.canExec (0x10590#64+BitVec.ofNat 64 (4*j.val)) 4=true

private theorem kernel_slice_fetch (s : State) (code : FastKernelCode s)
    (hr : s.status=.Running) (off len : Nat) (bound : off+len≤62)
    (frames : ∀ j<len,
      let t := execWords (((row64Words.drop off).take len).take j) s
      t.mem=s.mem ∧ t.status=s.status ∧ t.pc=0x10590#64+BitVec.ofNat 64 (4*(off+j))) :
    FetchTrace ((row64Words.drop off).take len) s := by
  apply fetch_trace_of_prefixes
  intro j
  have L : ((row64Words.drop off).take len).length=len := by
    simp [List.length_take, row64Words]; omega
  have J : j.val<len := by simpa only [L] using j.isLt
  let k : Fin 62 := ⟨off+j.val,by omega⟩
  have E : ((row64Words.drop off).take len)[j.val]=row64Words[k.val]'(by simp [row64Words]) := by
    simp [List.getElem_take,List.getElem_drop,k]
  have D : ∀ k : Fin 62, (Arm64.decode (row64Words[k.val]'(by simp [row64Words]))).isSome=true := by decide
  have H := D k
  have F := frames j.val J
  refine ⟨?_,F.2.1.trans hr,?_,?_,?_⟩
  · rw [E]
    cases hd : Arm64.decode (row64Words[k.val]'(by simp [row64Words])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · rw [F.2.2]
    have A : ∀ k : Fin 62, (0x10590#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact A k
  · rw [F.1,F.2.2]
    exact (code k).2
  · rw [F.1,F.2.2,E]
    exact (code k).1

theorem fast_guard_fetch (s : State) (pc : s.pc=0x10590)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 0).take 2) s := by
  apply kernel_slice_fetch s code hr 0 2 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 := by omega
  rcases J with J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide

theorem fast_widen_fetch (s : State) (pc : s.pc=0x10598)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 2).take 3) s := by
  apply kernel_slice_fetch s code hr 2 3 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases J with J|J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64=_
    rw [pc]; decide

theorem fast_dispatch_fetch (s : State) (pc : s.pc=0x105a4)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 5).take 2) s := by
  apply kernel_slice_fetch s code hr 5 2 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 := by omega
  rcases J with J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide

theorem fast_short_fetch (s : State) (pc : s.pc=0x105ac)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 7).take 2) s := by
  apply kernel_slice_fetch s code hr 7 2 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 := by omega
  rcases J with J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide

theorem fast_vector_setup_fetch (s : State) (pc : s.pc=0x105b4)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 9).take 6) s := by
  apply kernel_slice_fetch s code hr 9 6 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases J with J|J|J|J|J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64+4#64+4#64=_
    rw [pc]; decide

theorem fast_vector_exit_fetch (s : State) (pc : s.pc=0x10628)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 38).take 2) s := by
  apply kernel_slice_fetch s code hr 38 2 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 := by omega
  rcases J with J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide

theorem fast_tail_setup_fetch (s : State) (pc : s.pc=0x10630)
    (hr : s.status=.Running) (code : FastKernelCode s) :
    FetchTrace ((row64Words.drop 40).take 7) s := by
  apply kernel_slice_fetch s code hr 40 7 (by decide)
  intro j hj
  have J : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases J with J|J|J|J|J|J|J
  all_goals rw [J]
  all_goals dsimp only
  all_goals refine ⟨rfl,rfl,?_⟩
  · change s.pc=_
    rw [pc]; decide
  · change s.pc+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64+4#64+4#64=_
    rw [pc]; decide
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_
    rw [pc]; decide

end StereoApprox.Canonical
