import CanonicalReferenceInit

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem reference_source_add (s : Arm64.State) :
    execWords [0x8b0a010c] s=(s.writeReg64 (.gpr 12) (s.regs.read 8+s.regs.read 10)).advancePC := by
  change (s.writeReg64 (.gpr 12) (AddWithCarry64 (s.regs.read 8)
    (shiftVal .W64 (s.regs.read 10) .LSL 0) false).1).advancePC=_
  rw [show shiftVal .W64 (s.regs.read 10) .LSL 0=s.regs.read 10 by simp [shiftVal,shift64]]
  have E (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
    change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [E]

private theorem reference_source_move (s : Arm64.State) :
    execWords [0xaa0c03e9] s=(s.writeReg64 (.gpr 9) (s.regs.read 12)).advancePC := by
  change (s.writeReg64 (.gpr 9) (0#64 ||| shiftVal .W64 (s.regs.read 12) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

private theorem ref_zero_extend_zero (a : BitVec 32) : a.zeroExtend 64=0#64 ↔ a=0#32 := by bv_decide

private theorem reference_source_branch (s : Arm64.State) :
    execWords [0x350013d9] s=
      if (s.regs.read 25).truncate 32≠0 then s.setPC (s.pc+632#64) else s.advancePC := by
  change (if ((s.readReg .W32 (.gpr 25)==0#64)!=true) then s.setPC (s.pc+632#64) else s.advancePC)=_
  change (if ((((s.regs.read 25).truncate 32).zeroExtend 64==0#64)!=true) then _ else _)=_
  simp [ref_zero_extend_zero]

/-- The measured CV_32F direct-source path selects the converted row in
place; it executes no arithmetic conversion or source write. -/
theorem reference_float_source (s : Arm64.State) (pc : s.pc=0x157ebc#64)
    (type : (s.regs.read 25).truncate 32=5#32) :
    let t := execWords standardFloatSourceWords s
    t.pc=0x15813c#64 ∧ t.regs.read 9=s.regs.read 8+s.regs.read 10 ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧ (∀ r : BitVec 5, r≠9 → r≠12 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg64 (.gpr 12) (s.regs.read 8+s.regs.read 10)).advancePC
  let b := (a.writeReg64 (.gpr 9) (a.regs.read 12)).advancePC
  have T : (b.regs.read 25).truncate 32≠0 := by
    change (s.regs.read 25).truncate 32≠0
    rw [type]; decide
  dsimp only
  rw [show standardFloatSourceWords=[0x8b0a010c,0xaa0c03e9,0x350013d9] by decide,
    exec_cons,reference_source_add,exec_cons,reference_source_move,reference_source_branch,ite_eq_left T]
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+4#64+632#64=_
    rw [pc]; decide
  · intro r h9 h12
    change (if r=9 then _ else if r=12 then _ else s.regs.read r)=_
    rw [ite_eq_right h9,ite_eq_right h12]

private theorem reference_output_cmp (s : Arm64.State) :
    execWords [0x710055df] s=
      (s.setPState (AddWithCarry32 ((s.regs.read 14).truncate 32) (~~~21#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 14) 21 false s=_
  have H : (s.readReg .W32 (.gpr 14)).truncate 32=(s.regs.read 14).truncate 32 := by
    change (((s.regs.read 14).truncate 32).zeroExtend 64).truncate 32=_
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

private theorem reference_output_eq (a : BitVec 32) :
    (AddWithCarry32 a (~~~21#32) true).2.z=(a==21#32) := by
  change (((1#33+((~~~21#32).zeroExtend 33+a.zeroExtend 33)).truncate 32)==0#32)=_
  bv_decide

private theorem reference_output_load (s : Arm64.State) (w : BitVec 32) (r : BitVec 5) (off : BitVec 64)
    (hd : Arm64.decode w=some (.ldr .W64 .X64 false (.gpr r) (.Offset .sp off)))
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+off) 8=true) :
    execWords [w] s=(s.writeReg64 (.gpr r) (s.mem.read64 (s.sp+off))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+off) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr r) (s.mem.read64 (s.sp+off))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem reference_output_step_load (s : Arm64.State)
    (hr : s.mem.canRead (s.regs.read 10) 8=true) :
    execWords [0xf940014a] s=(s.writeReg64 (.gpr 10) (s.mem.read64 (s.regs.read 10))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 10+0#64) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 10) (s.mem.read64 (s.regs.read 10+0#64))).advancePC)=_
  simp only [BitVec.add_zero,hr,Bool.not_true,Bool.false_eq_true,ite_false]

/-- Actual CV32FC3 output row setup, including output data/stride loads and
the positive-width branch into reference row constants. -/
theorem reference_float_output (s : Arm64.State) (pc : s.pc=0x15813c#64)
    (type : (s.regs.read 14).truncate 32=21#32)
    (width : (s.regs.read 26).truncate 32≠0#32)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+376#64) 8=true)
    (h1 : s.mem.canRead (s.sp+432#64) 8=true)
    (h2 : s.mem.canRead (s.mem.read64 (s.sp+432#64)) 8=true) :
    let t := execWords standardFloatOutputWords s
    t.pc=0x158158#64 ∧ t.regs.read 27=s.mem.read64 (s.sp+376#64)+
      s.mem.read64 (s.mem.read64 (s.sp+432#64))*s.regs.read 24 ∧ t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠8 → r≠10 → r≠27 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 14).truncate 32) (~~~21#32) true).2).advancePC
  let b := a.advancePC
  let c := (b.writeReg64 (.gpr 8) (s.mem.read64 (s.sp+376#64))).advancePC
  let d := (c.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+432#64))).advancePC
  let e := (d.writeReg64 (.gpr 10) (s.mem.read64 (s.mem.read64 (s.sp+432#64)))).advancePC
  let f := (e.writeReg64 (.gpr 27) (s.mem.read64 (s.sp+376#64)+
    s.mem.read64 (s.mem.read64 (s.sp+432#64))*s.regs.read 24)).advancePC
  have A : execWords [0x710055df] s=a := reference_output_cmp s
  have Z : a.pstate.z=true := by
    change (AddWithCarry32 ((s.regs.read 14).truncate 32) (~~~21#32) true).2.z=_
    rw [reference_output_eq,type]; decide
  have B : execWords [0x540000a1] a=b := by
    change (if !a.pstate.z then a.setPC (a.pc+20#64) else a.advancePC)=_
    rw [Z]; rfl
  have C : execWords [0xf940bfe8] b=c := reference_output_load b _ 8 376 (by decide) ha h0
  have D : execWords [0xf940dbea] c=d := reference_output_load c _ 10 432 (by decide) ha h1
  have E : execWords [0xf940014a] d=e := reference_output_step_load d h2
  have F : execWords [0x9b18215b] e=f := by rfl
  have G : execWords [0x340008da] f=f.advancePC := by
    change (if (f.readReg .W32 (.gpr 26#5)==0#64) then f.setPC (f.pc+280#64) else f.advancePC)=_
    have N : f.readReg .W32 (.gpr 26#5)≠0#64 := by
      change ((s.regs.read 26).truncate 32).zeroExtend 64≠0#64
      exact fun h => width (ref_zero_extend_zero _ |>.mp h)
    rw [show (f.readReg .W32 (.gpr 26#5)==0#64)=false from beq_eq_false_iff_ne.mpr N]
    rfl
  dsimp only
  rw [show standardFloatOutputWords=[0x710055df,0x540000a1,0xf940bfe8,0xf940dbea,
    0xf940014a,0x9b18215b,0x340008da] by decide,
    exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,G]
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    rw [pc]; decide
  · intro r h8 h10 h27
    change (if r=27 then _ else if r=10 then _ else if r=10 then _ else if r=8 then _ else s.regs.read r)=_
    rw [ite_eq_right h27,ite_eq_right h10,ite_eq_right h10,ite_eq_right h8]

/-- Actual CV32F source-to-CV32FC3 output preparation, preserving all
row-constant stack data and selecting both row pointers. -/
theorem reference_float_row_prepare (s : Arm64.State) (pc : s.pc=0x157ebc#64)
    (srcType : (s.regs.read 25).truncate 32=5#32)
    (outType : (s.regs.read 14).truncate 32=21#32)
    (width : (s.regs.read 26).truncate 32≠0#32)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+376#64) 8=true)
    (h1 : s.mem.canRead (s.sp+432#64) 8=true)
    (h2 : s.mem.canRead (s.mem.read64 (s.sp+432#64)) 8=true) :
    let t := execWords (standardFloatSourceWords ++ standardFloatOutputWords) s
    t.pc=0x158158#64 ∧ t.regs.read 9=s.regs.read 8+s.regs.read 10 ∧
    t.regs.read 27=s.mem.read64 (s.sp+376#64)+
      s.mem.read64 (s.mem.read64 (s.sp+432#64))*s.regs.read 24 ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠8 → r≠9 → r≠10 → r≠12 → r≠27 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := execWords standardFloatSourceWords s
  have A := reference_float_source s pc srcType
  obtain ⟨apc,source,mem,sp,regs,simd⟩ := A
  have align : a.spAligned=true := by unfold State.spAligned; rw [sp]; exact ha
  have B := reference_float_output a apc
    (by rw [regs 14 (by decide) (by decide)]; exact outType)
    (by rw [regs 26 (by decide) (by decide)]; exact width) align
    (by rw [mem,sp]; exact h0) (by rw [mem,sp]; exact h1)
    (by rw [mem,sp]; exact h2)
  obtain ⟨bpc,output,bmem,bsp,bregs,bsimd⟩ := B
  dsimp only
  rw [exec_append]
  refine ⟨bpc,?_,?_,bmem.trans mem,bsp.trans sp,?_,?_⟩
  · rw [bregs 9 (by decide) (by decide) (by decide)]
    exact source
  · rw [output,mem,sp,regs 24 (by decide) (by decide)]
  · intro r h8 h9 h10 h12 h27
    exact (bregs r h8 h10 h27).trans (regs r h9 h12)
  · intro r; exact (bsimd r).trans (simd r)

end StereoApprox.Canonical
