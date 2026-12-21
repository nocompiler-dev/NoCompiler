import CanonicalCallerMinBranch
import CanonicalCallerRangeBranch

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def callerDispatch (s : Arm64.State) : Arm64.State :=
  let t := execWords fallbackRangeWords s
  if t.pc=0x1028f50 then callerMinBranch t else t

theorem caller_dispatch (s : Arm64.State) (d m : Fin 65536) (hp : s.pc=0x1028f40)
    (hr : s.mem.canRead (s.regs.read 10) 2=true)
    (hd : s.mem.readSized .H16 true (s.regs.read 10) = (BitVec.ofNat 16 d.val).signExtend 64)
    (hm : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)) :
    let t := callerDispatch s
    t.pc = (if admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)
      then 0x1028f30 else 0x1028ee4) ∧
    t.regs.read 12=((BitVec.ofNat 16 d.val).signExtend 32).zeroExtend 64 ∧
    t.regs.read 10=s.regs.read 10+2#64 ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5,r≠10 → r≠12 → r≠13 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5,r≠2 → t.readVReg64 r=s.readVReg64 r) := by
  let a := execWords fallbackRangeWords s
  have R := caller_range_branch s d hp hr hd
  have F := caller_range_frame s hr
  have eq : BitVec.ofNat 16 d.val = BitVec.ofNat 16 m.val ↔ d=m := by
    constructor
    · intro e
      apply Fin.ext
      have H := congrArg BitVec.toNat e
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt d.isLt,Nat.mod_eq_of_lt m.isLt] using H
    · intro e
      subst m
      rfl
  by_cases h : 16 ≤ (BitVec.ofNat 16 d.val).toInt ∧ (BitVec.ofNat 16 d.val).toInt ≤ 4096
  · have pc : a.pc=0x1028f50 := R.2.2.2.2.trans (ite_eq_left h)
    have D : (a.regs.read 12).truncate 32=(BitVec.ofNat 16 d.val).signExtend 32 := by
      rw [R.1]; simp
    have M := caller_min_branch a d m pc D ((F.2 0).trans hm) h.1 h.2
    have G := caller_min_frame a
    dsimp only [callerDispatch]
    rw [pc,ite_eq_left rfl]
    refine ⟨?_,?_,?_,G.1.trans R.2.2.1,G.2.2.1.trans R.2.2.2.1,?_,?_⟩
    · rw [M.2.2.2]
      by_cases he : d=m
      · rw [ite_eq_left he,ite_eq_right (show ¬admittedDisparity _ _ from fun H => H.2.2 (eq.mpr he))]
      · rw [ite_eq_right he,ite_eq_left (show admittedDisparity _ _ from ⟨h.1,h.2,fun e => he (eq.mp e)⟩)]
    · rw [G.2.1]; exact R.1
    · rw [G.2.1]; exact R.2.1
    · intro r h10 h12 h13
      rw [G.2.1]; exact F.1 r h10 h12 h13
    · intro r h2
      exact (G.2.2.2 r h2).trans (F.2 r)
  · have pc : a.pc=0x1028ee4 := R.2.2.2.2.trans (ite_eq_right h)
    dsimp only [callerDispatch]
    rw [pc,ite_eq_right (by decide)]
    refine ⟨?_,R.1,R.2.1,R.2.2.1,R.2.2.2.1,F.1,fun r _ => F.2 r⟩
    have hn : ¬admittedDisparity (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val) :=
      fun e => h ⟨e.1,e.2.1⟩
    rw [ite_eq_right hn]
    exact pc

end StereoApprox.Canonical
