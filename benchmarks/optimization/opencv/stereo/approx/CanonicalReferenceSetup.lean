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

/-- All sixteen scalar Q coefficients are loaded in row-major order,
preserving the original memory, GPRs, SP and running status. -/
theorem reference_q_loaded_values (s : Arm64.State) (ha : s.spAligned=true)
    (hr : ∀ p∈referenceQPairs, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
      s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true) :
    let t := execWords ((standardRowConstantsWords.drop 1).take 8) s
    t.readVReg64 1=s.mem.read64 (s.sp+224#64) ∧
    t.readVReg64 2=s.mem.read64 (s.sp+232#64) ∧
    t.readVReg64 3=s.mem.read64 (s.sp+240#64) ∧
    t.readVReg64 4=s.mem.read64 (s.sp+248#64) ∧
    t.readVReg64 5=s.mem.read64 (s.sp+256#64) ∧
    t.readVReg64 6=s.mem.read64 (s.sp+264#64) ∧
    t.readVReg64 7=s.mem.read64 (s.sp+272#64) ∧
    t.readVReg64 16=s.mem.read64 (s.sp+280#64) ∧
    t.readVReg64 17=s.mem.read64 (s.sp+288#64) ∧
    t.readVReg64 18=s.mem.read64 (s.sp+296#64) ∧
    t.readVReg64 19=s.mem.read64 (s.sp+304#64) ∧
    t.readVReg64 20=s.mem.read64 (s.sp+312#64) ∧
    t.readVReg64 21=s.mem.read64 (s.sp+320#64) ∧
    t.readVReg64 22=s.mem.read64 (s.sp+328#64) ∧
    t.readVReg64 23=s.mem.read64 (s.sp+336#64) ∧
    t.readVReg64 24=s.mem.read64 (s.sp+344#64) ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.status=s.status ∧
    t.pc=s.pc+32#64 := by
  dsimp only
  rw [reference_q_loads s ha hr]
  simp (config := {decide := true}) only [referenceQPairs,List.foldl_cons,List.foldl_nil,
    referenceQWrite,State.writeVReg64,State.writeVReg128,State.readVReg64,State.readVReg128,
    State.advancePC,VRegFile.write,VRegFile.read,BitVec.add_assoc,ite_true,ite_false,
    BitVec.truncate_eq_setWidth]
  all_goals simp (config := {decide := true})

/-- Actual unsigned row-index conversion at PC 0x158158. -/
theorem reference_row_y (s : Arm64.State) (y : Fin 2592)
    (hy : (s.regs.read 24).truncate 32=BitVec.ofNat 32 y.val) :
    let t := execWords [0x1e630300] s
    t.readVReg64 0=index64 y.val ∧ t.mem=s.mem ∧ t.regs=s.regs ∧
    t.sp=s.sp ∧ t.pc=s.pc+4#64 := by
  have E : execWords [0x1e630300] s =
      ((s.writeVReg64 0 (evalIntToFp64_32 true ((s.regs.read 24).truncate 32))).orFpsr
        (evalIntToFpFlags64_32 true ((s.regs.read 24).truncate 32))).advancePC := rfl
  dsimp only
  rw [E,hy]
  unfold index64
  simp [State.writeVReg64,State.writeVReg128,State.readVReg64,State.readVReg128,
    State.advancePC,State.orFpsr,VRegFile.write,VRegFile.read]

/-- Actual scalar minimum load at PC 0x158180. -/
theorem reference_row_minimum (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+192#64) 8=true) :
    let t := execWords [0xfd4063f9] s
    t.readVReg64 25=s.mem.read64 (s.sp+192#64) ∧ t.mem=s.mem ∧ t.regs=s.regs ∧
    t.sp=s.sp ∧ t.pc=s.pc+4#64 := by
  have E : execWords [0xfd4063f9] s =
      (s.writeVReg64 25 (s.mem.read64 (s.sp+192#64))).advancePC := by
    change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
      if !(s.mem.canRead (s.sp+192#64) 8) then s.setStatus (.Exception "permission fault") else
      (s.writeVReg64 25 (s.mem.read64 (s.sp+192#64))).advancePC) = _
    simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]
  dsimp only
  rw [E]
  simp [State.writeVReg64,State.writeVReg128,State.readVReg64,State.readVReg128,
    State.advancePC,VRegFile.write,VRegFile.read]

private theorem reference_width_cmp (s : Arm64.State) :
    execWords [0x7100075f] s =
      (s.setPState (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~1#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 26) 1 false s = _
  have H : (s.readReg .W32 (.gpr 26)).truncate 32 = (s.regs.read 26).truncate 32 := by
    change (((s.regs.read 26).truncate 32).zeroExtend 64).truncate 32 = _
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

private theorem reference_width_eq (a : BitVec 32) :
    (AddWithCarry32 a (~~~1#32) true).2.z=(a==1#32) := by
  change (((1#33+((~~~1#32).zeroExtend 33+a.zeroExtend 33)).truncate 32)==0#32) = _
  bv_decide

private theorem reference_width_branch (s : Arm64.State) :
    execWords [0x54000120] s =
      if s.pstate.z then s.setPC (s.pc+36#64) else s.advancePC := by rfl

/-- Measured width-one branch and scalar minimum load. -/
theorem reference_minimum_dispatch (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+192#64) 8=true) :
    let t := execWords (standardRowConstantsWords.drop 9) s
    t.readVReg64 25=s.mem.read64 (s.sp+192#64) ∧ t.mem=s.mem ∧ t.regs=s.regs ∧
    t.pc=(if (s.regs.read 26).truncate 32=1#32 then s.pc+44#64 else s.pc+12#64) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~1#32) true).2).advancePC
  let b := (a.writeVReg64 25 (a.mem.read64 (a.sp+192#64))).advancePC
  have E : execWords [0xfd4063f9] a=b := by
    change (if !a.spAligned then a.setStatus (.Exception "SP alignment fault") else
      if !(a.mem.canRead (a.sp+192#64) 8) then a.setStatus (.Exception "permission fault") else b)=_
    have A : a.spAligned=true := ha
    have R : a.mem.canRead (a.sp+192#64) 8=true := hr
    simp only [A,R,Bool.not_true,Bool.false_eq_true,ite_false]
  have Z : b.pstate.z=((s.regs.read 26).truncate 32==1#32) := reference_width_eq _
  dsimp only
  rw [show standardRowConstantsWords.drop 9=[0x7100075f,0xfd4063f9,0x54000120] by decide,
    exec_cons,reference_width_cmp,exec_cons,E,reference_width_branch,Z]
  simp only [beq_iff_eq]
  split
  · refine ⟨?_,rfl,rfl,?_⟩
    · simp [b,a,State.setPC,State.writeVReg64,State.writeVReg128,State.readVReg64,
        State.readVReg128,State.advancePC,State.setPState,VRegFile.write,VRegFile.read]
    · change s.pc+4#64+4#64+36#64=_; bv_omega
  · refine ⟨?_,rfl,rfl,?_⟩
    · simp [b,a,State.writeVReg64,State.writeVReg128,State.readVReg64,
        State.readVReg128,State.advancePC,State.setPState,VRegFile.write,VRegFile.read]
    · change s.pc+4#64+4#64+4#64=_; bv_omega

/-- Row conversion touches only D0 among the scalar constants. -/
theorem reference_row_y_live (s : Arm64.State) (r : BitVec 5) (hne : r≠0) :
    (execWords [0x1e630300] s).readVReg64 r=s.readVReg64 r := by
  have E : execWords [0x1e630300] s =
      ((s.writeVReg64 0 (evalIntToFp64_32 true ((s.regs.read 24).truncate 32))).orFpsr
        (evalIntToFpFlags64_32 true ((s.regs.read 24).truncate 32))).advancePC := rfl
  rw [E]
  change ((if r=0 then _ else s.readVReg128 r) : BitVec 128).truncate 64=_
  rw [ite_eq_right hne]
  rfl

/-- The Q loads leave D0 (row), D8 (zero) and D9 (one) intact. -/
theorem reference_q_loads_live (s : Arm64.State) (ha : s.spAligned=true)
    (hr : ∀ p∈referenceQPairs, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
      s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true) :
    let t := execWords ((standardRowConstantsWords.drop 1).take 8) s
    t.readVReg64 0=s.readVReg64 0 ∧ t.readVReg64 8=s.readVReg64 8 ∧
    t.readVReg64 9=s.readVReg64 9 := by
  dsimp only
  rw [reference_q_loads s ha hr]
  simp (config := {decide := true}) only [referenceQPairs,List.foldl_cons,List.foldl_nil,
    referenceQWrite,State.writeVReg64,State.writeVReg128,State.readVReg64,State.readVReg128,
    State.advancePC,VRegFile.write,VRegFile.read,ite_false]

theorem reference_minimum_dispatch_live (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+192#64) 8=true) :
    let t := execWords (standardRowConstantsWords.drop 9) s
    t.sp=s.sp ∧ t.status=s.status ∧ (∀ r : BitVec 5, r≠25 → t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~1#32) true).2).advancePC
  let b := (a.writeVReg64 25 (a.mem.read64 (a.sp+192#64))).advancePC
  have E : execWords [0xfd4063f9] a=b := by
    change (if !a.spAligned then a.setStatus (.Exception "SP alignment fault") else
      if !(a.mem.canRead (a.sp+192#64) 8) then a.setStatus (.Exception "permission fault") else b)=_
    have A : a.spAligned=true := ha
    have R : a.mem.canRead (a.sp+192#64) 8=true := hr
    simp only [A,R,Bool.not_true,Bool.false_eq_true,ite_false]
  dsimp only
  rw [show standardRowConstantsWords.drop 9=[0x7100075f,0xfd4063f9,0x54000120] by decide,
    exec_cons,reference_width_cmp,exec_cons,E,reference_width_branch]
  split <;> refine ⟨rfl,rfl,?_⟩ <;> intro r h25 <;>
    change ((if r=25 then _ else s.readVReg128 r) : BitVec 128).truncate 64=_ <;>
    rw [ite_eq_right h25] <;> rfl

theorem reference_q_prefix_frame (s : State) (ha : s.spAligned=true)
    (hr : ∀ p∈referenceQPairs, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
      s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true) (j : Fin 9) :
    let t := execWords (((standardRowConstantsWords.drop 1).take 8).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let ps := referenceQPairs.take j.val
  have E : ((standardRowConstantsWords.drop 1).take 8).take j.val=ps.map Prod.fst := by
    rw [show (standardRowConstantsWords.drop 1).take 8=referenceQPairs.map Prod.fst by decide]
    simp [ps,List.map_take]
  have D : ∀ p∈referenceQPairs, Arm64.decode p.1=some (.ldpSimd .D64 p.2.1 p.2.2.1 (.Offset .sp p.2.2.2)) := by
    intro p hp
    simp only [referenceQPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have L := reference_q_load_list s ps (fun p hp => D p (List.mem_of_mem_take hp)) ha
    (fun p hp => hr p (List.mem_of_mem_take hp))
  have frame (ps : List (BitVec 32 × BitVec 5 × BitVec 5 × BitVec 64)) (q : State) :
      let t := ps.foldl referenceQWrite q
      t.mem=q.mem ∧ t.status=q.status ∧ t.pc=q.pc+BitVec.ofNat 64 (4*ps.length) := by
    induction ps generalizing q with
    | nil => exact ⟨rfl,rfl,by change q.pc=q.pc+0#64; bv_omega⟩
    | cons p ps ih =>
      have A := reference_q_write_frame q p
      have B := ih (referenceQWrite q p)
      refine ⟨B.1.trans A.1,B.2.1.trans A.2.2.2,B.2.2.trans ?_⟩
      change (q.pc+4#64)+BitVec.ofNat 64 (4*ps.length)=_
      rw [List.length_cons,Nat.mul_succ,BitVec.ofNat_add]
      bv_omega
  have N : ps.length=j.val := by unfold ps; simp [referenceQPairs]; have := j.isLt; omega
  dsimp only
  rw [E,L]
  have F := frame ps s
  exact ⟨F.1,F.2.1,F.2.2.trans (by rw [N])⟩

theorem reference_minimum_prefix_frame (s : State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+192#64) 8=true) (j : Fin 3) :
    let t := execWords ((standardRowConstantsWords.drop 9).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~1#32) true).2).advancePC
  have E : execWords [0xfd4063f9] a=(a.writeVReg64 25 (a.mem.read64 (a.sp+192#64))).advancePC := by
    change (if !a.spAligned then a.setStatus (.Exception "SP alignment fault") else
      if !(a.mem.canRead (a.sp+192#64) 8) then a.setStatus (.Exception "permission fault") else (a.writeVReg64 25 (a.mem.read64 (a.sp+192#64))).advancePC)=_
    have A : a.spAligned=true := ha
    have R : a.mem.canRead (a.sp+192#64) 8=true := hr
    simp only [A,R,Bool.not_true,Bool.false_eq_true,ite_false]
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases J with J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show (standardRowConstantsWords.drop 9).take 1=[0x7100075f] by decide,reference_width_cmp]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show (standardRowConstantsWords.drop 9).take 2=[0x7100075f,0xfd4063f9] by decide,
      exec_cons,reference_width_cmp,E]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩

end StereoApprox.Canonical
