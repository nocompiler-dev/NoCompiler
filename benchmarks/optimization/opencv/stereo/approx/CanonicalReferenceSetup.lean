import CanonicalTransition

namespace StereoApprox.Canonical
open Arm64 NoCompiler StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Decoded D-register pair load from the measured stack frame. -/
theorem reference_pair_load (s : Arm64.State) (w : BitVec 32) (r q : BitVec 5) (off : BitVec 64)
    (hd : Arm64.decode w=some (.ldpSimd .D64 r q (.Offset .sp off)))
    (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+off) 8=true)
    (hq : s.mem.canRead (s.sp+off+8#64) 8=true) :
    execWords [w] s =
      ((s.writeVReg64 r (s.mem.read64 (s.sp+off))).writeVReg64 q
        (s.mem.read64 (s.sp+off+8#64))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+off) 8 && s.mem.canRead (s.sp+off+8#64) 8) then
      s.setStatus (.Exception "permission fault") else
    ((s.writeVReg64 r (s.mem.read64 (s.sp+off))).writeVReg64 q
      (s.mem.read64 (s.sp+off+8#64))).advancePC) = _
  simp only [ha,hr,hq,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_self]

/-- The actual first canonical Q pair is loaded from SP+224, with no
memory or GPR changes. -/
theorem reference_q_first_pair (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+224#64) 8=true)
    (hq : s.mem.canRead (s.sp+232#64) 8=true) :
    let t := execWords [0x6d4e0be1] s
    t.readVReg64 1=s.mem.read64 (s.sp+224#64) ∧
    t.readVReg64 2=s.mem.read64 (s.sp+232#64) ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.pc=s.pc+4#64 := by
  have E := reference_pair_load s 0x6d4e0be1 1 2 224 (by decide) ha hr
    (by change s.mem.canRead (s.sp+224#64+8#64) 8=true; rw [BitVec.add_assoc]; exact hq)
  dsimp only
  rw [E]
  simp only [BitVec.add_assoc,State.writeVReg64,State.writeVReg128,State.readVReg64,
    State.readVReg128,State.advancePC,VRegFile.write,VRegFile.read]
  simp (config := {decide := true})

/-- All eight D-register Q loads at the measured reference row entry. -/
def referenceQPairs : List (BitVec 32 × BitVec 5 × BitVec 5 × BitVec 64) :=
  [(0x6d4e0be1,1,2,224),(0x6d4f13e3,3,4,240),
   (0x6d501be5,5,6,256),(0x6d5143e7,7,16,272),
   (0x6d524bf1,17,18,288),(0x6d5353f3,19,20,304),
   (0x6d545bf5,21,22,320),(0x6d5563f7,23,24,336)]

private def referenceQWrite (s : Arm64.State) (p : BitVec 32 × BitVec 5 × BitVec 5 × BitVec 64) : Arm64.State :=
  ((s.writeVReg64 p.2.1 (s.mem.read64 (s.sp+p.2.2.2))).writeVReg64
    p.2.2.1 (s.mem.read64 (s.sp+p.2.2.2+8#64))).advancePC

private theorem reference_q_write_frame (s : Arm64.State) (p : BitVec 32 × BitVec 5 × BitVec 5 × BitVec 64) :
    let t := referenceQWrite s p
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.status=s.status := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem reference_q_load_list (s : Arm64.State)
    (ps : List (BitVec 32 × BitVec 5 × BitVec 5 × BitVec 64))
    (hd : ∀ p∈ps, Arm64.decode p.1=some (.ldpSimd .D64 p.2.1 p.2.2.1 (.Offset .sp p.2.2.2)))
    (ha : s.spAligned=true)
    (hr : ∀ p∈ps, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
      s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true) :
    execWords (ps.map Prod.fst) s=ps.foldl referenceQWrite s := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    have P := hr p (by simp)
    have E := reference_pair_load s p.1 p.2.1 p.2.2.1 p.2.2.2 (hd p (by simp)) ha P.1 P.2
    have F := reference_q_write_frame s p
    change execWords (p.1::ps.map Prod.fst) s=_
    rw [show p.1::ps.map Prod.fst = [p.1] ++ ps.map Prod.fst by rfl,exec_append,E]
    change execWords (ps.map Prod.fst) (referenceQWrite s p)=ps.foldl referenceQWrite (referenceQWrite s p)
    apply ih
    · intro q hq; exact hd q (by simp [hq])
    · unfold State.spAligned; rw [F.2.2.1]; exact ha
    · intro q hq; rw [F.1,F.2.2.1]; exact hr q (by simp [hq])

/-- Exact state update for the measured Q load block, derived from decoded
instructions with explicit stack read permissions. -/
theorem reference_q_loads (s : Arm64.State) (ha : s.spAligned=true)
    (hr : ∀ p∈referenceQPairs, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
      s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true) :
    execWords ((standardRowConstantsWords.drop 1).take 8) s=referenceQPairs.foldl referenceQWrite s := by
  rw [show (standardRowConstantsWords.drop 1).take 8=referenceQPairs.map Prod.fst by decide]
  apply reference_q_load_list s referenceQPairs _ ha hr
  intro p hp
  simp only [referenceQPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end StereoApprox.Canonical
