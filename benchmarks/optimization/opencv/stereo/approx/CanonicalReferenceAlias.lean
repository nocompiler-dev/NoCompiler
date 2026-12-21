import CanonicalTransition

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem reference_cmp_carry (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).2.c=decide (b≤a) := by
  change (1#65+((~~~b).zeroExtend 65+a.zeroExtend 65)).msb=_
  bv_decide

private theorem reference_alias_load (s : Arm64.State) (w : BitVec 32) (off : BitVec 64)
    (hd : Arm64.decode w=some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp off)))
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+off) 8=true) :
    execWords [w] s=(s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+off))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+off) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+off))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem reference_alias_add (s : Arm64.State) (w : BitVec 32) (r : BitVec 5)
    (hd : Arm64.decode w=some (.addSubShift .W64 .ADD (.gpr 10) (.gpr r) (.gpr 10) .LSL 0)) :
    execWords [w] s=(s.writeReg64 (.gpr 10) (s.readReg64 (.gpr r)+s.regs.read 10)).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (s.writeReg64 (.gpr 10) (AddWithCarry64 (s.readReg64 (.gpr r))
    (shiftVal .W64 (s.regs.read 10) .LSL 0) false).1).advancePC=_
  rw [show shiftVal .W64 (s.regs.read 10) .LSL 0=s.regs.read 10 by simp [shiftVal,shift64]]
  have add (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
    change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [add]

private theorem reference_alias_cmp (s : Arm64.State) (w : BitVec 32) (r : BitVec 5)
    (hd : Arm64.decode w=some (.addSubShift .W64 .SUBS .xzr (.gpr r) (.gpr 10) .LSL 0)) :
    execWords [w] s=(s.setPState (AddWithCarry64 (s.readReg64 (.gpr r)) (~~~s.regs.read 10) true).2).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (s.setPState (AddWithCarry64 (s.readReg64 (.gpr r))
    (~~~shiftVal .W64 (s.regs.read 10) .LSL 0) true).2).advancePC=_
  rw [show shiftVal .W64 (s.regs.read 10) .LSL 0=s.regs.read 10 by simp [shiftVal,shift64]]

/-- Both measured unsigned alias checks load the span, add the row base,
compare the other row base and branch on unsigned carry. -/
theorem reference_alias_check (s : Arm64.State) (lw aw cw bw : BitVec 32)
    (base other : BitVec 5) (off jump : BitVec 64)
    (hd0 : Arm64.decode lw=some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp off)))
    (hd1 : Arm64.decode aw=some (.addSubShift .W64 .ADD (.gpr 10) (.gpr base) (.gpr 10) .LSL 0))
    (hd2 : Arm64.decode cw=some (.addSubShift .W64 .SUBS .xzr (.gpr other) (.gpr 10) .LSL 0))
    (hd3 : Arm64.decode bw=some (.bCond .CS jump))
    (hb : base≠10) (ho : other≠10)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+off) 8=true) :
    let t := execWords [lw,aw,cw,bw] s
    t.pc=(if s.readReg64 (.gpr base)+s.mem.read64 (s.sp+off)≤s.readReg64 (.gpr other)
      then s.pc+12#64+jump else s.pc+16#64) ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+off))).advancePC
  let b := (a.writeReg64 (.gpr 10) (a.readReg64 (.gpr base)+a.regs.read 10)).advancePC
  let c := (b.setPState (AddWithCarry64 (b.readReg64 (.gpr other)) (~~~b.regs.read 10) true).2).advancePC
  have baseValue : a.readReg64 (.gpr base)=s.readReg64 (.gpr base) := by
    change (if base==31#5 then 0#64 else a.regs.read base)=(if base==31#5 then 0#64 else s.regs.read base)
    split
    · rfl
    · change (if base=10 then _ else s.regs.read base)=_
      rw [ite_eq_right hb]
  have otherValue : b.readReg64 (.gpr other)=s.readReg64 (.gpr other) := by
    change (if other==31#5 then 0#64 else b.regs.read other)=(if other==31#5 then 0#64 else s.regs.read other)
    split
    · rfl
    · change (if other=10 then _ else if other=10 then _ else s.regs.read other)=_
      rw [ite_eq_right ho,ite_eq_right ho]
  have C : c.pstate.c=decide (s.readReg64 (.gpr base)+s.mem.read64 (s.sp+off)≤s.readReg64 (.gpr other)) := by
    change (AddWithCarry64 (b.readReg64 (.gpr other)) (~~~(a.readReg64 (.gpr base)+s.mem.read64 (s.sp+off))) true).2.c=_
    rw [reference_cmp_carry,baseValue,otherValue]
  have J : execWords [bw] c=if c.pstate.c then c.setPC (c.pc+jump) else c.advancePC := by
    unfold execWords
    simp only [List.foldl_cons,List.foldl_nil,hd3]
    rfl
  dsimp only
  rw [exec_cons,reference_alias_load s lw off hd0 ha hr,exec_cons,reference_alias_add a aw base hd1,
    exec_cons,reference_alias_cmp b cw other hd2,J,C]
  by_cases h : s.readReg64 (.gpr base)+s.mem.read64 (s.sp+off)≤s.readReg64 (.gpr other)
  · rw [show decide _=true from decide_eq_true h,ite_eq_left h]
    refine ⟨?_,rfl,rfl,?_,fun _ => rfl⟩
    · change s.pc+4#64+4#64+4#64+jump=_; bv_omega
    · intro r h10
      change (if r=10 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h10,ite_eq_right h10]
  · rw [show decide _=false from decide_eq_false h,ite_eq_right h]
    refine ⟨?_,rfl,rfl,?_,fun _ => rfl⟩
    · change s.pc+4#64+4#64+4#64+4#64=_; bv_omega
    · intro r h10
      change (if r=10 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h10,ite_eq_right h10]

theorem reference_alias_first (s : Arm64.State) (pc : s.pc=0x158188#64)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+104#64) 8=true) :
    let t := execWords (standardRowAliasWords.take 4) s
    t.pc=(if s.regs.read 9+s.mem.read64 (s.sp+104#64)≤s.regs.read 27
      then 0x15835c#64 else 0x158198#64) ∧ t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  have H := reference_alias_check s 0xf94037ea 0x8b0a012a 0xeb0a037f 0x54000e42
    9 27 104 456 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha hr
  dsimp only at H ⊢
  rw [show standardRowAliasWords.take 4=[0xf94037ea,0x8b0a012a,0xeb0a037f,0x54000e42] by decide]
  refine ⟨?_,H.2⟩
  rw [H.1,pc]
  rfl

theorem reference_alias_second (s : Arm64.State) (pc : s.pc=0x158198#64)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+88#64) 8=true) :
    let t := execWords (standardRowAliasWords.drop 4) s
    t.pc=(if s.regs.read 27+s.mem.read64 (s.sp+88#64)≤s.regs.read 9
      then 0x15835c#64 else 0x1581a8#64) ∧ t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  have H := reference_alias_check s 0xf9402fea 0x8b0a036a 0xeb0a013f 0x54000dc2
    27 9 88 440 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha hr
  dsimp only at H ⊢
  rw [show standardRowAliasWords.drop 4=[0xf9402fea,0x8b0a036a,0xeb0a013f,0x54000dc2] by decide]
  refine ⟨?_,H.2⟩
  rw [H.1,pc]
  rfl

/-- Actual reference alias dispatch executes the second check only if the
first branch falls through. Both safe nonoverlap orders reach vector setup. -/
def referenceAliasDispatch (s : Arm64.State) : Arm64.State :=
  let a := execWords (standardRowAliasWords.take 4) s
  if a.pc=0x158198#64 then execWords (standardRowAliasWords.drop 4) a else a

theorem reference_alias_dispatch (s : Arm64.State) (pc : s.pc=0x158188#64)
    (ha : s.spAligned=true)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true) :
    let t := referenceAliasDispatch s
    t.pc=(if s.regs.read 9+s.mem.read64 (s.sp+104#64)≤s.regs.read 27 ∨
      s.regs.read 27+s.mem.read64 (s.sp+88#64)≤s.regs.read 9
      then 0x15835c#64 else 0x1581a8#64) ∧ t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := execWords (standardRowAliasWords.take 4) s
  have A := reference_alias_first s pc ha hr1
  by_cases h : s.regs.read 9+s.mem.read64 (s.sp+104#64)≤s.regs.read 27
  · have P : a.pc=0x15835c#64 := by rw [A.1,ite_eq_left h]
    dsimp only [referenceAliasDispatch]
    have J : a.pc≠0x158198#64 := by rw [P]; decide
    rw [ite_eq_right J,ite_eq_left (Or.inl h)]
    exact ⟨P,A.2⟩
  · have P : a.pc=0x158198#64 := by rw [A.1,ite_eq_right h]
    have align : a.spAligned=true := by unfold State.spAligned; rw [A.2.2.1]; exact ha
    have R : a.mem.canRead (a.sp+88#64) 8=true := by rw [A.2.1,A.2.2.1]; exact hr2
    have B := reference_alias_second a P align R
    dsimp only [referenceAliasDispatch]
    rw [ite_eq_left P]
    refine ⟨?_,B.2.1.trans A.2.1,B.2.2.1.trans A.2.2.1,?_,?_⟩
    · rw [B.1,A.2.2.2.1 27 (by decide),A.2.2.2.1 9 (by decide),A.2.1,A.2.2.1]
      simp only [h,false_or]
    · intro r hr; exact (B.2.2.2.1 r hr).trans (A.2.2.2.1 r hr)
    · intro r; exact (B.2.2.2.2 r).trans (A.2.2.2.2 r)

theorem reference_alias_prefix_frame (s : State) (lw aw cw bw : BitVec 32)
    (base other : BitVec 5) (off : BitVec 64)
    (hd0 : Arm64.decode lw=some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp off)))
    (hd1 : Arm64.decode aw=some (.addSubShift .W64 .ADD (.gpr 10) (.gpr base) (.gpr 10) .LSL 0))
    (hd2 : Arm64.decode cw=some (.addSubShift .W64 .SUBS .xzr (.gpr other) (.gpr 10) .LSL 0))
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+off) 8=true) (j : Fin 4) :
    let t := execWords ([lw,aw,cw,bw].take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := (s.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+off))).advancePC
  let b := (a.writeReg64 (.gpr 10) (a.readReg64 (.gpr base)+a.regs.read 10)).advancePC
  have A := reference_alias_load s lw off hd0 ha hr
  have B := reference_alias_add a aw base hd1
  have C := reference_alias_cmp b cw other hd2
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show [lw,aw,cw,bw].take 1=[lw] by rfl]
    rw [A]; exact ⟨rfl,rfl,rfl⟩
  · rw [show [lw,aw,cw,bw].take 2=[lw,aw] by rfl]
    rw [exec_cons,A,B]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show [lw,aw,cw,bw].take 3=[lw,aw,cw] by rfl]
    rw [exec_cons,A,exec_cons,B,C]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

theorem reference_alias_check_status (s : State) (lw aw cw bw : BitVec 32)
    (base other : BitVec 5) (off jump : BitVec 64)
    (hd0 : Arm64.decode lw=some (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp off)))
    (hd1 : Arm64.decode aw=some (.addSubShift .W64 .ADD (.gpr 10) (.gpr base) (.gpr 10) .LSL 0))
    (hd2 : Arm64.decode cw=some (.addSubShift .W64 .SUBS .xzr (.gpr other) (.gpr 10) .LSL 0))
    (hd3 : Arm64.decode bw=some (.bCond .CS jump))
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+off) 8=true) :
    (execWords [lw,aw,cw,bw] s).status=s.status := by
  let t := execWords [lw,aw,cw] s
  have F := reference_alias_prefix_frame s lw aw cw bw base other off hd0 hd1 hd2 ha hr ⟨3,by decide⟩
  have E : execWords [lw,aw,cw,bw] s=execWords [bw] t := by unfold t; rw [← exec_append]; rfl
  have H (q : State) : (execWords [bw] q).status=q.status := by
    unfold execWords
    simp only [List.foldl_cons,List.foldl_nil,hd3]
    change (if q.pstate.c then q.setPC (q.pc+jump) else q.advancePC).status=_
    split <;> rfl
  exact (congrArg State.status E).trans ((H t).trans F.2.1)

end StereoApprox.Canonical
