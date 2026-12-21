import CanonicalCallerELF
import CanonicalFastRun

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def callerFallbackDenominatorWords := callerFallbackWords.take 4

/-- The caller's signed-short normalization restores the original signed
disparity before multiplying it by the binary64 constant. -/
theorem caller_fallback_denominator (s : Arm64.State) (d : BitVec 16)
    (hd : (s.regs.read 12).truncate 16 = d)
    (hc : s.readVReg64 13 = 0x3fe4000000000000) :
    let t := execWords callerFallbackDenominatorWords s
    t.readVReg64 2 = evalIntToFp64_32 false (d.signExtend 32) ∧
    t.readVReg64 3 = fallbackDenominator64 d ∧ t.mem = s.mem := by
  dsimp only
  have H : (execWords (callerFallbackWords.take 2) s).regs.read 12 =
      (d.signExtend 32).zeroExtend 64 := by
    rw [← hd]
    have E (v : BitVec 64) : evalBitfield .W32 .SBFM (v &&& 0xffff) (v &&& 0xffff) 0 15 =
        ((v.truncate 16).signExtend 32).zeroExtend 64 := by
      unfold evalBitfield
      simp only [show Nat.shiftLeft 1 16 - 1 = 65535 by decide]
      bv_decide
    change _ = _
    have F : execWords (callerFallbackWords.take 2) s =
      ((s.writeReg32 (.gpr 12) ((s.regs.read 12).truncate 16 |>.zeroExtend 32)).advancePC.writeReg32
        (.gpr 12) (((s.regs.read 12).truncate 16).signExtend 32)).advancePC := by
      have M (v : BitVec 64) : (v.truncate 32 &&& 0xffff#32) = (v.truncate 16).zeroExtend 32 := by bv_decide
      have I : execWords [0x12003d8c] s =
        (s.writeReg32 (.gpr 12) ((s.regs.read 12).truncate 16 |>.zeroExtend 32)).advancePC := by
        change (s.writeReg .W32 (.gpr 12) (evalLogical .W32 .AND (s.readReg .W32 (.gpr 12)) 0x0000ffff0000ffff s.pstate).1).advancePC = _
        simp only [evalLogical,State.readReg,State.readReg32,State.readReg64,State.writeReg]
        have L (v : BitVec 64) : (((v.truncate 32).zeroExtend 64 &&& 0x0000ffff0000ffff#64).truncate 32).zeroExtend 64 =
            ((v.truncate 16).zeroExtend 32).zeroExtend 64 := by bv_decide
        change State.advancePC (s.writeReg64 (.gpr 12)
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.read 12)) &&& 0x0000ffff0000ffff#64)))))) = _
        rw [L]
        simp [State.writeReg32]
      rw [show callerFallbackWords.take 2 = [0x12003d8c,0x13003d8c] by decide,exec_cons,I]
      have J (v : BitVec 64) : (evalBitfield .W32 .SBFM (v &&& 0xffff) (v &&& 0xffff) 0 15).truncate 32 =
          (v.truncate 16).signExtend 32 := by rw [E]; simp
      let q := (s.writeReg32 (.gpr 12) ((s.regs.read 12).truncate 16 |>.zeroExtend 32)).advancePC
      change (q.writeReg32 (.gpr 12) ((evalBitfield .W32 .SBFM (q.readReg .W32 (.gpr 12)) (q.readReg .W32 (.gpr 12)) 0 15).truncate 32)).advancePC = _
      have K : q.readReg .W32 (.gpr 12) = s.regs.read 12 &&& 0xffff := by
        change (((((s.regs.read 12).truncate 16).zeroExtend 32).zeroExtend 64).truncate 32).zeroExtend 64 = _
        have Q (v : BitVec 64) : ((((v.truncate 16).zeroExtend 32).zeroExtend 64).truncate 32).zeroExtend 64 = v &&& 0xffff := by bv_decide
        exact Q _
      rw [K,J]
    rw [F]
    rfl
  rw [show callerFallbackDenominatorWords = callerFallbackWords.take 2 ++ [0x1e620182,0x1e6d0843] by decide,exec_append]
  let a := execWords (callerFallbackWords.take 2) s
  have A : execWords [0x1e620182] a =
    ((a.writeVReg64 2 (evalIntToFp64_32 false ((a.regs.read 12).truncate 32))).orFpsr
      (evalIntToFpFlags64_32 false ((a.regs.read 12).truncate 32))).advancePC := by rfl
  have B (q : Arm64.State) : execWords [0x1e6d0843] q =
      ((q.writeVReg64 3 (fpMul64 (q.readVReg64 2) (q.readVReg64 13))).orFpsr
        (fpMul64Flags (q.readVReg64 2) (q.readVReg64 13))).advancePC := rfl
  change _ = _ at H
  have ha : a.regs.read 12 = (d.signExtend 32).zeroExtend 64 := H
  have hc' : a.readVReg64 13 = 0x3fe4000000000000 := hc
  rw [exec_cons,A,B]
  refine ⟨?_,?_,rfl⟩
  · change ((evalIntToFp64_32 false ((a.regs.read 12).truncate 32)).zeroExtend 128).truncate 64 = _
    rw [ha]; simp
  · change ((fpMul64 (((evalIntToFp64_32 false ((a.regs.read 12).truncate 32)).zeroExtend 128).truncate 64) (a.readVReg64 13)).zeroExtend 128).truncate 64 = _
    rw [ha,hc']; simp [fallbackDenominator64]

end StereoApprox.Canonical
