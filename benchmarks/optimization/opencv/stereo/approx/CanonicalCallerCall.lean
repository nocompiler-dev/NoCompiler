import CanonicalCallerELF
import RowBody
import CanonicalAxis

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
private theorem y_center_neg : ∀ height : Fin 2593, 0<height.val →
    fpMul32 (evalIntToFp32_32 false (-BitVec.ofNat 32 height.val)) 0x3f000000 =
      fpNeg32 (center32 height.val) := by native_decide

private theorem y_center_class : ∀ height : Fin 2593,
    ∀ q : Bool, fpFormat32.unpackFp (center32 height.val) ≠ .nan q := by native_decide

private theorem y_index_class : ∀ row : Fin 2592,
    ∀ q : Bool, fpFormat32.unpackFp (evalIntToFp32_32 true (BitVec.ofNat 32 row.val)) ≠ .nan q := by native_decide

private theorem y_zero_height : ∀ row : Fin 2592,
    fpAdd32 (evalIntToFp32_32 true (BitVec.ofNat 32 row.val))
      (fpMul32 (evalIntToFp32_32 false 0#32) 0x3f000000) = axis32 0 row.val := by native_decide

theorem caller_y_exact (height : Fin 2593) (row : Fin 2592) :
    fpAdd32 (evalIntToFp32_32 true (BitVec.ofNat 32 row.val))
      (fpMul32 (evalIntToFp32_32 false (-BitVec.ofNat 32 height.val)) 0x3f000000) =
      axis32 height.val row.val := by
  by_cases h : 0<height.val
  · rw [y_center_neg height h]
    unfold axis32 fpAdd32 fpSub32 fpSub fpNeg32
    have H : processNaNs2 fpFormat32 (evalIntToFp32_32 true (BitVec.ofNat 32 row.val)) (center32 height.val) = none := by
      unfold processNaNs2
      split <;> try rfl
      all_goals
        exfalso
        first
        | apply y_index_class row; assumption
        | apply y_center_class height; assumption
    rw [H]
  · have E : height.val=0 := by omega
    rw [E]
    exact y_zero_height row

theorem caller_y_setup (s : Arm64.State)
    (height : Fin 2593) (row : Fin 2592)
    (hpc : s.pc=0x1028cd0)
    (ha : checkAddrSPAligned s (.Offset .sp 96#64)=true)
    (h0 : s.mem.canRead (s.readReg64 .sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.readReg64 .sp+104#64) 8=true)
    (hy : (s.regs.read 28).truncate 32=BitVec.ofNat 32 row.val)
    (hh : (s.regs.read 8).truncate 32= -BitVec.ofNat 32 height.val)
    (hc : s.readVReg32 8=0x3f000000#32) :
    let t := execWords callerYSetupWords s
    t.readVReg32 0=axis32 height.val row.val ∧
    t.regs.read 2=s.mem.read64 (s.readReg64 .sp+104#64)+
      s.mem.read64 (s.readReg64 .sp+96#64)*s.regs.read 28 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=0x1028ce8 := by
  let a := execWords [0x1e230380] s
  have L (q : Arm64.State)
    (ha' : checkAddrSPAligned q (.Offset .sp 96#64)=true)
    (h0' : q.mem.canRead (q.readReg64 .sp+96#64) 8=true)
    (h1' : q.mem.canRead (q.readReg64 .sp+104#64) 8=true) :
      execWords [0xa94627ea] q =
        ((q.writeReg64 (.gpr 10) (q.mem.read64 (q.readReg64 .sp+96#64))).writeReg64
          (.gpr 9) (q.mem.read64 (q.readReg64 .sp+104#64))).advancePC := by
    change execLdp .W64 false (.gpr 10) (.gpr 9) (.Offset .sp 96#64) q=_
    unfold execLdp
    rw [ha']
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    change (if !(q.mem.canRead (q.readReg64 .sp+96#64) 8 &&
      q.mem.canRead (q.readReg64 .sp+96#64+8#64) 8) then _ else _) = _
    rw [show ∀ a : BitVec 64, a+96#64+8#64=a+104#64 by intro a; bv_omega,h0',h1']
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
    change ((q.writeReg64 (.gpr 10) (q.mem.read64 (q.readReg64 .sp+96#64))).writeReg64
      (.gpr 9) (q.mem.read64 (q.readReg64 .sp+96#64+8#64))).advancePC = _
    rw [show ∀ a : BitVec 64, a+96#64+8#64=a+104#64 by intro a; bv_omega]
  dsimp only
  rw [show callerYSetupWords=[0x1e230380,0xa94627ea,0x9b1c2542,0x1e220101,0x1e280821,0x1e212800] by decide,
    exec_cons,exec_cons,L a ha h0 h1]
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · change ((fpAdd32 ((evalIntToFp32_32 true ((s.regs.read 28).truncate 32)).zeroExtend 128 |>.truncate 32)
      ((fpMul32 ((evalIntToFp32_32 false ((s.regs.read 8).truncate 32)).zeroExtend 128 |>.truncate 32) (s.readVReg32 8)).zeroExtend 128 |>.truncate 32)).zeroExtend 128 |>.truncate 32) = _
    simp only [show ∀ v : BitVec 32, (v.zeroExtend 128).truncate 32=v by intro v; simp]
    rw [hy,hh,hc]
    exact caller_y_exact height row
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_
    rw [hpc]; decide

#print axioms caller_y_setup
/-- The measured BLR setup preserves the caller's SP, callee-saved GPRs
and the fallback's two live SIMD constants. -/
theorem caller_kernel_call_frame (s : Arm64.State)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+80#64) 8=true) :
    let t := execWords callerCallWords s
    t.sp=s.sp ∧ (∀ r : BitVec 5, 19≤r.toNat → r≠30 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=13 ∨ r=14 → t.readVReg64 r=s.readVReg64 r) := by
  let a := execWords [0x52a88f48,0x1e270101,0xaa1303e0,0xaa1703e1] s
  have L : execWords [0xf9402be8] a =
      (a.writeReg64 (.gpr 8) (a.mem.read64 (a.sp+80#64))).advancePC := by
    change (if !a.spAligned then a.setStatus (.Exception "SP alignment fault") else
      if !(a.mem.canRead (a.sp+80#64) 8) then a.setStatus (.Exception "permission fault") else
      (a.writeReg64 (.gpr 8) (a.mem.read64 (a.sp+80#64))).advancePC)=_
    have A : a.spAligned=true := ha
    have H : a.mem.canRead (a.sp+80#64) 8=true := hr
    simp only [A,H,Bool.not_true,Bool.false_eq_true,ite_false]
  have E : execWords callerCallWords s=execWords [0xf9402be8,0xd63f0100] a := by
    unfold a
    rw [show callerCallWords=[0x52a88f48,0x1e270101,0xaa1303e0,0xaa1703e1]++[0xf9402be8,0xd63f0100] by decide,exec_append]
  dsimp only
  rw [E,exec_cons,L]
  refine ⟨rfl,?_,?_⟩
  · intro r hr h30
    have h8 : r≠8 := by intro e; subst r; contradiction
    have h0 : r≠0 := by intro e; subst r; contradiction
    have h1 : r≠1 := by intro e; subst r; contradiction
    change (if r=30 then _ else if r=8 then _ else if r=1 then _ else if r=0 then _
      else if r=8 then _ else s.regs.read r)=_
    rw [ite_eq_right h30,ite_eq_right h8,ite_eq_right h1,ite_eq_right h0,ite_eq_right h8]
  · intro r hr; rcases hr with rfl|rfl <;> rfl

end StereoApprox.Canonical
