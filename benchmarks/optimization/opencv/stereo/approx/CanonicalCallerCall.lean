import CanonicalCallerELF
import RowBody

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem caller_kernel_call (s : Arm64.State)
    (hpc : s.pc=0x1028d28)
    (ha : checkAddrSPAligned s (.Offset .sp 80#64)=true)
    (hr : s.mem.canRead (s.readReg64 .sp+80#64) 8=true) :
    let t := execWords callerCallWords s
    t.regs.read 0=s.regs.read 19 ∧ t.regs.read 1=s.regs.read 23 ∧
    t.regs.read 2=s.regs.read 2 ∧ t.regs.read 3=s.regs.read 3 ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.readVReg32 1=0x447a0000#32 ∧
    t.pc=s.mem.read64 (s.readReg64 .sp+80#64) ∧
    t.readReg64 .lr=0x1028d40 ∧ t.mem=s.mem ∧ t.status=s.status := by
  let a := execWords [0x52a88f48,0x1e270101,0xaa1303e0,0xaa1703e1] s
  have A : a.readReg64 .sp=s.readReg64 .sp ∧ a.mem=s.mem ∧
      checkAddrSPAligned a (.Offset .sp 80#64)=checkAddrSPAligned s (.Offset .sp 80#64) := ⟨rfl,rfl,rfl⟩
  have H (q : Arm64.State)
      (ha' : checkAddrSPAligned q (.Offset .sp 80#64)=true)
      (hr' : q.mem.canRead (q.readReg64 .sp+80#64) 8=true) :
      execWords [0xf9402be8] q =
        (q.writeReg64 (.gpr 8) (q.mem.read64 (q.readReg64 .sp+80#64))).advancePC := by
    change execLdr .W64 .X64 false (.gpr 8) (.Offset .sp 80#64) q = _
    unfold execLdr
    rw [ha']
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    change (if !(q.mem.canRead (q.readReg64 .sp+80#64) 8) then _ else _) = _
    rw [hr']
    rfl
  have E : execWords callerCallWords s = execWords [0xf9402be8,0xd63f0100] a := by
    unfold a
    rw [show callerCallWords=[0x52a88f48,0x1e270101,0xaa1303e0,0xaa1703e1]++[0xf9402be8,0xd63f0100] by decide]
    unfold execWords
    rw [List.foldl_append]
  dsimp only
  rw [E,exec_cons,H a (A.2.2.trans ha) (by rw [A.1,A.2.1]; exact hr)]
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  · change 0#64 ||| (s.regs.read 19 <<< 0) = _
    simp
  · change 0#64 ||| (s.regs.read 23 <<< 0) = _
    simp
  change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_
  rw [hpc]; decide

#print axioms caller_kernel_call
end StereoApprox.Canonical
