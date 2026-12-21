import CanonicalCallerModeMemory
import CanonicalCallerCall
import NoCompiler.ISA.AArch64.Lowering.Pair

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem caller_mode_store_out (s : State) (ha : s.spAligned=true)
    (hw : s.mem.canWrite (s.sp+88#64) 8=true) :
    execWords [0xf9002fe2] s =
      (s.setMem (s.mem.write64 (s.sp+88#64) (s.regs.read 2))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canWrite (s.sp+88#64) 8) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write64 (s.sp+88#64) (s.regs.read 2))).advancePC)=_
  simp only [ha,hw,Bool.not_true,Bool.false_eq_true,ite_false]

theorem caller_mode_store_y (s : State) (ha : s.spAligned=true)
    (hw : s.mem.canWrite (s.sp+128#64) 16=true) :
    execWords [0x3d8023e0] s =
      (s.setMem (s.mem.write128 (s.sp+128#64) (s.readVReg128 0))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canWrite (s.sp+128#64) 16) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write128 (s.sp+128#64) (s.readVReg128 0))).advancePC)=_
  simp only [ha,hw,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem caller_mode_cmp (s : State) :
    execWords [0x71000b5f] s=(s.setPState
      (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~2#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 26) 2 false s=_
  have H : (s.readReg .W32 (.gpr 26)).truncate 32=(s.regs.read 26).truncate 32 := by
    change (((s.regs.read 26).truncate 32).zeroExtend 64).truncate 32=_
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

theorem caller_fp64_mode (s : State) (pc : s.pc=0x1028ce8)
    (mode : (s.regs.read 26).truncate 32=0#32)
    (ha : s.spAligned=true)
    (h0 : s.mem.canWrite (s.sp+88#64) 8=true)
    (h1 : s.mem.canWrite (s.sp+128#64) 16=true) :
    let t := execWords callerModeWords s
    t.pc=0x1028d28 ∧ t.mem=callerModeMemory s ∧ t.regs=s.regs ∧
    t.vregs=s.vregs ∧ t.sp=s.sp ∧ t.status=s.status := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~2#32) true).2).advancePC
  let b := (a.setMem (a.mem.write64 (a.sp+88#64) (a.regs.read 2))).advancePC
  have A : execWords [0xf9002fe2] a=b := caller_mode_store_out a ha h0
  have M : b.mem=s.mem.write64 (s.sp+88#64) (s.regs.read 2) := rfl
  have H : b.mem.canWrite (b.sp+128#64) 16=true := by
    change (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).canWrite (s.sp+128#64) 16=true
    rw [show (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).canWrite (s.sp+128#64) 16 = s.mem.canWrite (s.sp+128#64) 16 from
      Lowering.canWrite_after_store s.mem .X64 (s.sp+88#64) (s.regs.read 2) (s.sp+128#64) 16]
    exact h1
  let c := (b.setMem (b.mem.write128 (b.sp+128#64) (b.readVReg128 0))).advancePC
  have B : execWords [0x3d8023e0] b=c := caller_mode_store_y b ha H
  have Z : c.pstate.z=false := by
    change (AddWithCarry32 ((s.regs.read 26).truncate 32) (~~~(2#32)) true).2.z=false
    rw [mode]
    decide
  dsimp only
  rw [show callerModeWords=[0x71000b5f,0xf9002fe2,0x3d8023e0,0x540001a1] by decide,
    exec_cons,caller_mode_cmp,exec_cons,A,exec_cons,B]
  have J : execWords [0x540001a1] c = if !c.pstate.z then c.setPC (c.pc+52#64) else c.advancePC := rfl
  rw [J,Z]
  simp only [Bool.not_false,ite_true]
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  change s.pc+4#64+4#64+4#64+52#64=_
  rw [pc]
  decide

#print axioms caller_fp64_mode
end StereoApprox.Canonical
