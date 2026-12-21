import RowBody
import NoCompiler.ISA.AArch64.Model.Adequacy

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row

/-- A decoded instruction corresponds to the actual fetched hardware step
under executable-byte and running-status hypotheses. -/
theorem fetched_word (s : Arm64.State) (w : BitVec 32) (i : Arm64.Instr)
    (hd : Arm64.decode w = some i)
    (hr : s.status = .Running)
    (ha : s.pc.toNat % 4 = 0)
    (hx : s.mem.canExec s.pc 4 = true)
    (hm : s.mem.read32 s.pc = w) :
    HwStep Arm64.noSyscalls s (execWords [w] s) ∧
    (∀ t, HwStep Arm64.noSyscalls s t → t = execWords [w] s) := by
  have F : fetchMem s.mem s.pc = some i := by
    simp [NoCompiler.ISA.AArch64.fetchMem,ha,hx,hm,hd]
  have X : fetchExt s.mem s.pc = none := by
    simp [fetchExt,ha,hx,hm,decodeAll,hd]
  have E : execWords [w] s = execHardware Arm64.noSyscalls i s := by
    unfold execWords
    simp only [List.foldl_cons,List.foldl_nil,hd]
    cases i <;> try rfl
    rename_i a b
    cases a <;> by_cases h : b=0#16 <;> simp [execHardware,exec,h] <;> rfl
  rw [E]
  refine ⟨.decoded hr F,?_⟩
  intro t H
  cases H with
  | decoded _ f => rw [F] at f; cases f; rfl
  | halt _ f _ => rw [F] at f; cases f
  | ext _ f => rw [X] at f; cases f

#print axioms fetched_word
/-- Explicit fetch obligations for a decoded slice. Each word must actually
be present at the PC reached by its predecessor, with executable permissions. -/
def FetchTrace : List (BitVec 32) → Arm64.State → Prop
  | [], _ => True
  | w::ws, s => (∃ i, Arm64.decode w = some i) ∧ s.status = .Running ∧
      s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ s.mem.read32 s.pc = w ∧
      FetchTrace ws (execWords [w] s)

theorem fetched_trace (ws : List (BitVec 32)) (s : Arm64.State)
    (h : FetchTrace ws s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t = execWords ws s) s := by
  induction ws generalizing s with
  | nil => exact .done rfl
  | cons w ws ih =>
    obtain ⟨⟨i,hd⟩,hr,ha,hx,hm,H⟩ := h
    have F := fetched_word s w i hd hr ha hx hm
    refine .step trivial ⟨_,F.1⟩ ?_
    intro t ht
    rw [F.2 t ht]
    exact ih _ H

#print axioms fetched_trace
theorem fetch_trace_of_prefixes (ws : List (BitVec 32)) (s : Arm64.State)
    (h : ∀ j : Fin ws.length,
      let t := execWords (ws.take j.val) s
      (∃ i, Arm64.decode ws[j.val]=some i) ∧ t.status=.Running ∧
      t.pc.toNat%4=0 ∧ t.mem.canExec t.pc 4=true ∧ t.mem.read32 t.pc=ws[j.val]) :
    FetchTrace ws s := by
  induction ws generalizing s with
  | nil => trivial
  | cons w ws ih =>
    have H := h ⟨0,by simp⟩
    change (∃ i, Arm64.decode w=some i) ∧ s.status=.Running ∧
      s.pc.toNat%4=0 ∧ s.mem.canExec s.pc 4=true ∧ s.mem.read32 s.pc=w at H
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2,ih _ (fun j => h ⟨j.val+1,by simpa using j.isLt⟩)⟩

#print axioms fetch_trace_of_prefixes
end StereoApprox.Canonical
