import BMSadArithmetic
namespace StereoApprox
open Arm64
set_option maxHeartbeats 200000

/-- The original and shortened loop branches go back to the same loop head,
    or the replacement runs four padding instructions on fallthrough. -/
def finishBranch (head : BitVec 64) (s : Arm64.State) : Arm64.State :=
  let result := executeWords [0x54fffe6d] s
  if result.pc = head then result else executeWords [0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f] result

theorem branch_a (s t : Arm64.State) (hs : s.pc = 0x165d0c#64) (ht : t.pc = 0x165cfc#64)
    (hp : s.pstate = t.pstate) :
    (executeWords [0x54fffded] s).pc = (finishBranch 0x165cc8 t).pc := by
  change (if ConditionHolds .LE s.pstate then s.setPC (s.pc + (-68#64)) else s.advancePC).pc = _
  unfold finishBranch
  change _ = (if (if ConditionHolds .LE t.pstate then t.setPC (t.pc + (-52#64)) else t.advancePC).pc = 0x165cc8 then
      (if ConditionHolds .LE t.pstate then t.setPC (t.pc + (-52#64)) else t.advancePC)
    else executeWords [0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f]
      (if ConditionHolds .LE t.pstate then t.setPC (t.pc + (-52#64)) else t.advancePC)).pc
  rw [hp]
  cases h : ConditionHolds .LE t.pstate <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, State.setPC, State.advancePC, hs, ht] <;> rfl

theorem branch_b (s t : Arm64.State) (hs : s.pc = 0x16702c#64) (ht : t.pc = 0x16701c#64)
    (hp : s.pstate = t.pstate) :
    (executeWords [0x54fffded] s).pc = (finishBranch 0x166fe8 t).pc := by
  change (if ConditionHolds .LE s.pstate then s.setPC (s.pc + (-68#64)) else s.advancePC).pc = _
  unfold finishBranch
  change _ = (if (if ConditionHolds .LE t.pstate then t.setPC (t.pc + (-52#64)) else t.advancePC).pc = 0x166fe8 then
      (if ConditionHolds .LE t.pstate then t.setPC (t.pc + (-52#64)) else t.advancePC)
    else executeWords [0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f]
      (if ConditionHolds .LE t.pstate then t.setPC (t.pc + (-52#64)) else t.advancePC)).pc
  rw [hp]
  cases h : ConditionHolds .LE t.pstate <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, State.setPC, State.advancePC, hs, ht] <;> rfl

end StereoApprox
