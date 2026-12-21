import CanonicalELF
import CanonicalMath

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem read_write (s : Arm64.State) (r d : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 d v).readVReg128 r = if r=d then v else s.readVReg128 r := rfl
private theorem read_advance (s : Arm64.State) (r : BitVec 5) : s.advancePC.readVReg128 r = s.readVReg128 r := rfl
private theorem read_flags (s : Arm64.State) (r : BitVec 5) (f : BitVec 32) : (s.orFpsr f).readVReg128 r = s.readVReg128 r := rfl
private theorem trunc32 (x : BitVec 32) : (x.zeroExtend 128).truncate 32 = x := by simp
private theorem trunc64 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by simp

private theorem effect_1f5b203c (s : Arm64.State) : execWords [0x1f5b203c] s =
    ((s.writeVReg64 28 (evalFp3Op64 false false (s.readVReg64 1) (s.readVReg64 27) (s.readVReg64 8))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 1) (s.readVReg64 27) (s.readVReg64 8))).advancePC := by rfl
private theorem read_1f5b203c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5b203c] s).readVReg128 r = if r = 28 then (evalFp3Op64 false false (s.readVReg64 1) (s.readVReg64 27) (s.readVReg64 8)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5b203c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f40705c (s : Arm64.State) : execWords [0x1f40705c] s =
    ((s.writeVReg64 28 (evalFp3Op64 false false (s.readVReg64 2) (s.readVReg64 0) (s.readVReg64 28))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 2) (s.readVReg64 0) (s.readVReg64 28))).advancePC := by rfl
private theorem read_1f40705c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f40705c] s).readVReg128 r = if r = 28 then (evalFp3Op64 false false (s.readVReg64 2) (s.readVReg64 0) (s.readVReg64 28)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f40705c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5b20bd (s : Arm64.State) : execWords [0x1f5b20bd] s =
    ((s.writeVReg64 29 (evalFp3Op64 false false (s.readVReg64 5) (s.readVReg64 27) (s.readVReg64 8))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 5) (s.readVReg64 27) (s.readVReg64 8))).advancePC := by rfl
private theorem read_1f5b20bd (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5b20bd] s).readVReg128 r = if r = 29 then (evalFp3Op64 false false (s.readVReg64 5) (s.readVReg64 27) (s.readVReg64 8)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5b20bd, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5a707c (s : Arm64.State) : execWords [0x1f5a707c] s =
    ((s.writeVReg64 28 (evalFp3Op64 false false (s.readVReg64 3) (s.readVReg64 26) (s.readVReg64 28))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 3) (s.readVReg64 26) (s.readVReg64 28))).advancePC := by rfl
private theorem read_1f5a707c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5a707c] s).readVReg128 r = if r = 28 then (evalFp3Op64 false false (s.readVReg64 3) (s.readVReg64 26) (s.readVReg64 28)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5a707c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f4074dd (s : Arm64.State) : execWords [0x1f4074dd] s =
    ((s.writeVReg64 29 (evalFp3Op64 false false (s.readVReg64 6) (s.readVReg64 0) (s.readVReg64 29))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 6) (s.readVReg64 0) (s.readVReg64 29))).advancePC := by rfl
private theorem read_1f4074dd (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f4074dd] s).readVReg128 r = if r = 29 then (evalFp3Op64 false false (s.readVReg64 6) (s.readVReg64 0) (s.readVReg64 29)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f4074dd, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5b223e (s : Arm64.State) : execWords [0x1f5b223e] s =
    ((s.writeVReg64 30 (evalFp3Op64 false false (s.readVReg64 17) (s.readVReg64 27) (s.readVReg64 8))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 17) (s.readVReg64 27) (s.readVReg64 8))).advancePC := by rfl
private theorem read_1f5b223e (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5b223e] s).readVReg128 r = if r = 30 then (evalFp3Op64 false false (s.readVReg64 17) (s.readVReg64 27) (s.readVReg64 8)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5b223e, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5a74fd (s : Arm64.State) : execWords [0x1f5a74fd] s =
    ((s.writeVReg64 29 (evalFp3Op64 false false (s.readVReg64 7) (s.readVReg64 26) (s.readVReg64 29))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 7) (s.readVReg64 26) (s.readVReg64 29))).advancePC := by rfl
private theorem read_1f5a74fd (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5a74fd] s).readVReg128 r = if r = 29 then (evalFp3Op64 false false (s.readVReg64 7) (s.readVReg64 26) (s.readVReg64 29)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5a74fd, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f407a5e (s : Arm64.State) : execWords [0x1f407a5e] s =
    ((s.writeVReg64 30 (evalFp3Op64 false false (s.readVReg64 18) (s.readVReg64 0) (s.readVReg64 30))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 18) (s.readVReg64 0) (s.readVReg64 30))).advancePC := by rfl
private theorem read_1f407a5e (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f407a5e] s).readVReg128 r = if r = 30 then (evalFp3Op64 false false (s.readVReg64 18) (s.readVReg64 0) (s.readVReg64 30)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f407a5e, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5a7a7e (s : Arm64.State) : execWords [0x1f5a7a7e] s =
    ((s.writeVReg64 30 (evalFp3Op64 false false (s.readVReg64 19) (s.readVReg64 26) (s.readVReg64 30))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 19) (s.readVReg64 26) (s.readVReg64 30))).advancePC := by rfl
private theorem read_1f5a7a7e (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5a7a7e] s).readVReg128 r = if r = 30 then (evalFp3Op64 false false (s.readVReg64 19) (s.readVReg64 26) (s.readVReg64 30)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5a7a7e, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7c289c (s : Arm64.State) : execWords [0x1e7c289c] s =
    ((s.writeVReg64 28 (evalFp2Op64 2 (s.readVReg64 4) (s.readVReg64 28))).orFpsr (evalFp2OpFlags64 2 (s.readVReg64 4) (s.readVReg64 28))).advancePC := by rfl
private theorem read_1e7c289c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7c289c] s).readVReg128 r = if r = 28 then (evalFp2Op64 2 (s.readVReg64 4) (s.readVReg64 28)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7c289c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5b22bb (s : Arm64.State) : execWords [0x1f5b22bb] s =
    ((s.writeVReg64 27 (evalFp3Op64 false false (s.readVReg64 21) (s.readVReg64 27) (s.readVReg64 8))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 21) (s.readVReg64 27) (s.readVReg64 8))).advancePC := by rfl
private theorem read_1f5b22bb (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5b22bb] s).readVReg128 r = if r = 27 then (evalFp3Op64 false false (s.readVReg64 21) (s.readVReg64 27) (s.readVReg64 8)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5b22bb, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f406edb (s : Arm64.State) : execWords [0x1f406edb] s =
    ((s.writeVReg64 27 (evalFp3Op64 false false (s.readVReg64 22) (s.readVReg64 0) (s.readVReg64 27))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 22) (s.readVReg64 0) (s.readVReg64 27))).advancePC := by rfl
private theorem read_1f406edb (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f406edb] s).readVReg128 r = if r = 27 then (evalFp3Op64 false false (s.readVReg64 22) (s.readVReg64 0) (s.readVReg64 27)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f406edb, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7d2a1d (s : Arm64.State) : execWords [0x1e7d2a1d] s =
    ((s.writeVReg64 29 (evalFp2Op64 2 (s.readVReg64 16) (s.readVReg64 29))).orFpsr (evalFp2OpFlags64 2 (s.readVReg64 16) (s.readVReg64 29))).advancePC := by rfl
private theorem read_1e7d2a1d (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7d2a1d] s).readVReg128 r = if r = 29 then (evalFp2Op64 2 (s.readVReg64 16) (s.readVReg64 29)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7d2a1d, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1f5a6efb (s : Arm64.State) : execWords [0x1f5a6efb] s =
    ((s.writeVReg64 27 (evalFp3Op64 false false (s.readVReg64 23) (s.readVReg64 26) (s.readVReg64 27))).orFpsr (evalFp3OpFlags64 false false (s.readVReg64 23) (s.readVReg64 26) (s.readVReg64 27))).advancePC := by rfl
private theorem read_1f5a6efb (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1f5a6efb] s).readVReg128 r = if r = 27 then (evalFp3Op64 false false (s.readVReg64 23) (s.readVReg64 26) (s.readVReg64 27)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1f5a6efb, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7b2b1b (s : Arm64.State) : execWords [0x1e7b2b1b] s =
    ((s.writeVReg64 27 (evalFp2Op64 2 (s.readVReg64 24) (s.readVReg64 27))).orFpsr (evalFp2OpFlags64 2 (s.readVReg64 24) (s.readVReg64 27))).advancePC := by rfl
private theorem read_1e7b2b1b (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7b2b1b] s).readVReg128 r = if r = 27 then (evalFp2Op64 2 (s.readVReg64 24) (s.readVReg64 27)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7b2b1b, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7e2a9e (s : Arm64.State) : execWords [0x1e7e2a9e] s =
    ((s.writeVReg64 30 (evalFp2Op64 2 (s.readVReg64 20) (s.readVReg64 30))).orFpsr (evalFp2OpFlags64 2 (s.readVReg64 20) (s.readVReg64 30))).advancePC := by rfl
private theorem read_1e7e2a9e (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7e2a9e] s).readVReg128 r = if r = 30 then (evalFp2Op64 2 (s.readVReg64 20) (s.readVReg64 30)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7e2a9e, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e62439c (s : Arm64.State) : execWords [0x1e62439c] s =
    ((s.writeVReg32 28 (evalFpCvt64To32 (s.readVReg64 28))).orFpsr (evalFpCvt64To32Flags (s.readVReg64 28))).advancePC := by rfl
private theorem read_1e62439c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e62439c] s).readVReg128 r = if r = 28 then (evalFpCvt64To32 (s.readVReg64 28)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e62439c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e6243bd (s : Arm64.State) : execWords [0x1e6243bd] s =
    ((s.writeVReg32 29 (evalFpCvt64To32 (s.readVReg64 29))).orFpsr (evalFpCvt64To32Flags (s.readVReg64 29))).advancePC := by rfl
private theorem read_1e6243bd (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e6243bd] s).readVReg128 r = if r = 29 then (evalFpCvt64To32 (s.readVReg64 29)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e6243bd, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e6243de (s : Arm64.State) : execWords [0x1e6243de] s =
    ((s.writeVReg32 30 (evalFpCvt64To32 (s.readVReg64 30))).orFpsr (evalFpCvt64To32Flags (s.readVReg64 30))).advancePC := by rfl
private theorem read_1e6243de (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e6243de] s).readVReg128 r = if r = 30 then (evalFpCvt64To32 (s.readVReg64 30)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e6243de, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7b193b (s : Arm64.State) : execWords [0x1e7b193b] s =
    ((s.writeVReg64 27 (evalFp2Op64 1 (s.readVReg64 9) (s.readVReg64 27))).orFpsr (evalFp2OpFlags64 1 (s.readVReg64 9) (s.readVReg64 27))).advancePC := by rfl
private theorem read_1e7b193b (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7b193b] s).readVReg128 r = if r = 27 then (evalFp2Op64 1 (s.readVReg64 9) (s.readVReg64 27)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7b193b, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e22c39c (s : Arm64.State) : execWords [0x1e22c39c] s =
    ((s.writeVReg64 28 (evalFpCvt32To64 (s.readVReg32 28))).orFpsr (evalFpCvt32To64Flags (s.readVReg32 28))).advancePC := by rfl
private theorem read_1e22c39c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e22c39c] s).readVReg128 r = if r = 28 then (evalFpCvt32To64 (s.readVReg32 28)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e22c39c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7c0b7c (s : Arm64.State) : execWords [0x1e7c0b7c] s =
    ((s.writeVReg64 28 (evalFp2Op64 0 (s.readVReg64 27) (s.readVReg64 28))).orFpsr (evalFp2OpFlags64 0 (s.readVReg64 27) (s.readVReg64 28))).advancePC := by rfl
private theorem read_1e7c0b7c (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7c0b7c] s).readVReg128 r = if r = 28 then (evalFp2Op64 0 (s.readVReg64 27) (s.readVReg64 28)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7c0b7c, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e22c3bd (s : Arm64.State) : execWords [0x1e22c3bd] s =
    ((s.writeVReg64 29 (evalFpCvt32To64 (s.readVReg32 29))).orFpsr (evalFpCvt32To64Flags (s.readVReg32 29))).advancePC := by rfl
private theorem read_1e22c3bd (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e22c3bd] s).readVReg128 r = if r = 29 then (evalFpCvt32To64 (s.readVReg32 29)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e22c3bd, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7d0b7d (s : Arm64.State) : execWords [0x1e7d0b7d] s =
    ((s.writeVReg64 29 (evalFp2Op64 0 (s.readVReg64 27) (s.readVReg64 29))).orFpsr (evalFp2OpFlags64 0 (s.readVReg64 27) (s.readVReg64 29))).advancePC := by rfl
private theorem read_1e7d0b7d (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7d0b7d] s).readVReg128 r = if r = 29 then (evalFp2Op64 0 (s.readVReg64 27) (s.readVReg64 29)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7d0b7d, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e22c3de (s : Arm64.State) : execWords [0x1e22c3de] s =
    ((s.writeVReg64 30 (evalFpCvt32To64 (s.readVReg32 30))).orFpsr (evalFpCvt32To64Flags (s.readVReg32 30))).advancePC := by rfl
private theorem read_1e22c3de (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e22c3de] s).readVReg128 r = if r = 30 then (evalFpCvt32To64 (s.readVReg32 30)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e22c3de, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e7e0b7b (s : Arm64.State) : execWords [0x1e7e0b7b] s =
    ((s.writeVReg64 27 (evalFp2Op64 0 (s.readVReg64 27) (s.readVReg64 30))).orFpsr (evalFp2OpFlags64 0 (s.readVReg64 27) (s.readVReg64 30))).advancePC := by rfl
private theorem read_1e7e0b7b (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e7e0b7b] s).readVReg128 r = if r = 27 then (evalFp2Op64 0 (s.readVReg64 27) (s.readVReg64 30)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e7e0b7b, read_advance, read_flags]; exact read_write _ _ _ _

private theorem effect_1e62437b (s : Arm64.State) : execWords [0x1e62437b] s =
    ((s.writeVReg32 27 (evalFpCvt64To32 (s.readVReg64 27))).orFpsr (evalFpCvt64To32Flags (s.readVReg64 27))).advancePC := by rfl
private theorem read_1e62437b (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e62437b] s).readVReg128 r = if r = 27 then (evalFpCvt64To32 (s.readVReg64 27)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e62437b, read_advance, read_flags]; exact read_write _ _ _ _

/-- The measured four homogeneous dot products, with the exact FMADD and
FADD operand order. The cut follows LDR/FCVT/UCVTF for the pixel. -/
def dotWords := (standardScalarWords.drop 3).take 16

def dot (x y d a b c e zero : BitVec 64) : BitVec 64 :=
    evalFp2Op64 2 e (evalFp3Op64 false false c d (evalFp3Op64 false false b y
      (evalFp3Op64 false false a x zero)))

theorem standard_scalar_dot (s : Arm64.State) :
    let t := execWords dotWords s
    t.readVReg64 28 = dot (s.readVReg64 27) (s.readVReg64 0) (s.readVReg64 26) (s.readVReg64 1) (s.readVReg64 2) (s.readVReg64 3) (s.readVReg64 4) (s.readVReg64 8) ∧
    t.readVReg64 29 = dot (s.readVReg64 27) (s.readVReg64 0) (s.readVReg64 26) (s.readVReg64 5) (s.readVReg64 6) (s.readVReg64 7) (s.readVReg64 16) (s.readVReg64 8) ∧
    t.readVReg64 30 = dot (s.readVReg64 27) (s.readVReg64 0) (s.readVReg64 26) (s.readVReg64 17) (s.readVReg64 18) (s.readVReg64 19) (s.readVReg64 20) (s.readVReg64 8) ∧
    t.readVReg64 27 = dot (s.readVReg64 27) (s.readVReg64 0) (s.readVReg64 26) (s.readVReg64 21) (s.readVReg64 22) (s.readVReg64 23) (s.readVReg64 24) (s.readVReg64 8) := by
  simp (config := {decide := true}) only [dotWords, standardScalarWords, List.drop, List.take, exec_cons,
    read_1f5b203c, read_1f40705c, read_1f5b20bd, read_1f5a707c, read_1f4074dd, read_1f5b223e, read_1f5a74fd, read_1f407a5e, read_1f5a7a7e, read_1e7c289c, read_1f5b22bb, read_1f406edb, read_1e7d2a1d, read_1f5a6efb, read_1e7b2b1b, read_1e7e2a9e, State.readVReg64, trunc64, dot, ite_true, ite_false]

/-- The actual post-dot-product arithmetic through X/Z narrowing, before the
missing-value comparison. Y is still binary64 and is narrowed later. -/
def scaleWords := (standardScalarWords.drop 19).take 12

theorem standard_scalar_scale (s : Arm64.State) (hone : s.readVReg64 9 = 0x3ff0000000000000) :
    let t := execWords scaleWords s
    t.readVReg32 28 = standardCoordinate (s.readVReg64 28) (s.readVReg64 27) ∧
    evalFpCvt64To32 (t.readVReg64 29) = standardCoordinate (s.readVReg64 29) (s.readVReg64 27) ∧
    t.readVReg32 27 = standardCoordinate (s.readVReg64 30) (s.readVReg64 27) := by
  simp (config := {decide := true}) only [scaleWords, standardScalarWords, List.drop, List.take, exec_cons,
    read_1e62439c, read_1e6243bd, read_1e6243de, read_1e7b193b, read_1e22c39c, read_1e7c0b7c, read_1e22c3bd, read_1e7d0b7d, read_1e62439c, read_1e22c3de, read_1e7e0b7b, read_1e62437b, State.readVReg32, State.readVReg64, trunc32, trunc64, ite_true, ite_false, standardCoordinate] at hone ⊢
  rw [hone]; exact ⟨rfl,rfl,rfl⟩

/-- The measured load and index conversion at the scalar iteration head. -/
def scalarInputWords := standardScalarWords.take 3

def scalarInputAddr (s : Arm64.State) := s.regs.read 9 + (s.regs.read 10 <<< 2)

private theorem scalar_load (s : Arm64.State) (hr : s.mem.canRead (scalarInputAddr s) 4 = true) :
    execWords [0xbc6a793a] s = (s.writeVReg32 26 (s.mem.read32 (scalarInputAddr s))).advancePC := by
  change (if !(s.mem.canRead (scalarInputAddr s) 4) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg32 26 (s.mem.read32 (scalarInputAddr s))).advancePC) = _
  simp [hr]

private theorem scalar_widen (s : Arm64.State) : execWords [0x1e22c35a] s =
    ((s.writeVReg64 26 (evalFpCvt32To64 (s.readVReg32 26))).orFpsr
      (evalFpCvt32To64Flags (s.readVReg32 26))).advancePC := rfl
private theorem scalar_index (s : Arm64.State) : execWords [0x1e63015b] s =
    ((s.writeVReg64 27 (evalIntToFp64_32 true ((s.regs.read 10).truncate 32))).orFpsr
      (evalIntToFpFlags64_32 true ((s.regs.read 10).truncate 32))).advancePC := rfl

theorem scalar_input (s : Arm64.State) (hr : s.mem.canRead (scalarInputAddr s) 4 = true) :
    let t := execWords scalarInputWords s
    t.readVReg64 26 = evalFpCvt32To64 (s.mem.read32 (scalarInputAddr s)) ∧
    t.readVReg64 27 = evalIntToFp64_32 true ((s.regs.read 10).truncate 32) ∧
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status ∧
    (∀ j : BitVec 5, j ≠ 26 → j ≠ 27 → t.readVReg128 j = s.readVReg128 j) := by
  dsimp only
  rw [show scalarInputWords = [0xbc6a793a,0x1e22c35a,0x1e63015b] by decide,exec_cons,scalar_load s hr]
  refine ⟨?_, ?_, rfl,rfl,rfl,?_⟩
  · change ((evalFpCvt32To64 ((s.mem.read32 (scalarInputAddr s)).zeroExtend 128 |>.truncate 32)).zeroExtend 128).truncate 64 = _
    simp
  · change ((evalIntToFp64_32 true ((s.regs.read 10).truncate 32)).zeroExtend 128).truncate 64 = _
    simp
  · intro j h26 h27
    rw [exec_cons,scalar_widen,scalar_index]
    simp only [State.advancePC,State.orFpsr,State.writeVReg64,State.writeVReg32,State.writeVReg128,
      VRegFile.write,VRegFile.read,State.readVReg128,h26,h27,ite_false]


private theorem frame_1f5b203c (s : Arm64.State) :
    (execWords [0x1f5b203c] s).mem = s.mem ∧ (execWords [0x1f5b203c] s).regs = s.regs ∧
    (execWords [0x1f5b203c] s).status = s.status := by
  rw [effect_1f5b203c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f40705c (s : Arm64.State) :
    (execWords [0x1f40705c] s).mem = s.mem ∧ (execWords [0x1f40705c] s).regs = s.regs ∧
    (execWords [0x1f40705c] s).status = s.status := by
  rw [effect_1f40705c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5b20bd (s : Arm64.State) :
    (execWords [0x1f5b20bd] s).mem = s.mem ∧ (execWords [0x1f5b20bd] s).regs = s.regs ∧
    (execWords [0x1f5b20bd] s).status = s.status := by
  rw [effect_1f5b20bd]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5a707c (s : Arm64.State) :
    (execWords [0x1f5a707c] s).mem = s.mem ∧ (execWords [0x1f5a707c] s).regs = s.regs ∧
    (execWords [0x1f5a707c] s).status = s.status := by
  rw [effect_1f5a707c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f4074dd (s : Arm64.State) :
    (execWords [0x1f4074dd] s).mem = s.mem ∧ (execWords [0x1f4074dd] s).regs = s.regs ∧
    (execWords [0x1f4074dd] s).status = s.status := by
  rw [effect_1f4074dd]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5b223e (s : Arm64.State) :
    (execWords [0x1f5b223e] s).mem = s.mem ∧ (execWords [0x1f5b223e] s).regs = s.regs ∧
    (execWords [0x1f5b223e] s).status = s.status := by
  rw [effect_1f5b223e]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5a74fd (s : Arm64.State) :
    (execWords [0x1f5a74fd] s).mem = s.mem ∧ (execWords [0x1f5a74fd] s).regs = s.regs ∧
    (execWords [0x1f5a74fd] s).status = s.status := by
  rw [effect_1f5a74fd]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f407a5e (s : Arm64.State) :
    (execWords [0x1f407a5e] s).mem = s.mem ∧ (execWords [0x1f407a5e] s).regs = s.regs ∧
    (execWords [0x1f407a5e] s).status = s.status := by
  rw [effect_1f407a5e]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5a7a7e (s : Arm64.State) :
    (execWords [0x1f5a7a7e] s).mem = s.mem ∧ (execWords [0x1f5a7a7e] s).regs = s.regs ∧
    (execWords [0x1f5a7a7e] s).status = s.status := by
  rw [effect_1f5a7a7e]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7c289c (s : Arm64.State) :
    (execWords [0x1e7c289c] s).mem = s.mem ∧ (execWords [0x1e7c289c] s).regs = s.regs ∧
    (execWords [0x1e7c289c] s).status = s.status := by
  rw [effect_1e7c289c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5b22bb (s : Arm64.State) :
    (execWords [0x1f5b22bb] s).mem = s.mem ∧ (execWords [0x1f5b22bb] s).regs = s.regs ∧
    (execWords [0x1f5b22bb] s).status = s.status := by
  rw [effect_1f5b22bb]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f406edb (s : Arm64.State) :
    (execWords [0x1f406edb] s).mem = s.mem ∧ (execWords [0x1f406edb] s).regs = s.regs ∧
    (execWords [0x1f406edb] s).status = s.status := by
  rw [effect_1f406edb]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7d2a1d (s : Arm64.State) :
    (execWords [0x1e7d2a1d] s).mem = s.mem ∧ (execWords [0x1e7d2a1d] s).regs = s.regs ∧
    (execWords [0x1e7d2a1d] s).status = s.status := by
  rw [effect_1e7d2a1d]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1f5a6efb (s : Arm64.State) :
    (execWords [0x1f5a6efb] s).mem = s.mem ∧ (execWords [0x1f5a6efb] s).regs = s.regs ∧
    (execWords [0x1f5a6efb] s).status = s.status := by
  rw [effect_1f5a6efb]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7b2b1b (s : Arm64.State) :
    (execWords [0x1e7b2b1b] s).mem = s.mem ∧ (execWords [0x1e7b2b1b] s).regs = s.regs ∧
    (execWords [0x1e7b2b1b] s).status = s.status := by
  rw [effect_1e7b2b1b]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7e2a9e (s : Arm64.State) :
    (execWords [0x1e7e2a9e] s).mem = s.mem ∧ (execWords [0x1e7e2a9e] s).regs = s.regs ∧
    (execWords [0x1e7e2a9e] s).status = s.status := by
  rw [effect_1e7e2a9e]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e62439c (s : Arm64.State) :
    (execWords [0x1e62439c] s).mem = s.mem ∧ (execWords [0x1e62439c] s).regs = s.regs ∧
    (execWords [0x1e62439c] s).status = s.status := by
  rw [effect_1e62439c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e6243bd (s : Arm64.State) :
    (execWords [0x1e6243bd] s).mem = s.mem ∧ (execWords [0x1e6243bd] s).regs = s.regs ∧
    (execWords [0x1e6243bd] s).status = s.status := by
  rw [effect_1e6243bd]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e6243de (s : Arm64.State) :
    (execWords [0x1e6243de] s).mem = s.mem ∧ (execWords [0x1e6243de] s).regs = s.regs ∧
    (execWords [0x1e6243de] s).status = s.status := by
  rw [effect_1e6243de]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7b193b (s : Arm64.State) :
    (execWords [0x1e7b193b] s).mem = s.mem ∧ (execWords [0x1e7b193b] s).regs = s.regs ∧
    (execWords [0x1e7b193b] s).status = s.status := by
  rw [effect_1e7b193b]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e22c39c (s : Arm64.State) :
    (execWords [0x1e22c39c] s).mem = s.mem ∧ (execWords [0x1e22c39c] s).regs = s.regs ∧
    (execWords [0x1e22c39c] s).status = s.status := by
  rw [effect_1e22c39c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7c0b7c (s : Arm64.State) :
    (execWords [0x1e7c0b7c] s).mem = s.mem ∧ (execWords [0x1e7c0b7c] s).regs = s.regs ∧
    (execWords [0x1e7c0b7c] s).status = s.status := by
  rw [effect_1e7c0b7c]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e22c3bd (s : Arm64.State) :
    (execWords [0x1e22c3bd] s).mem = s.mem ∧ (execWords [0x1e22c3bd] s).regs = s.regs ∧
    (execWords [0x1e22c3bd] s).status = s.status := by
  rw [effect_1e22c3bd]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7d0b7d (s : Arm64.State) :
    (execWords [0x1e7d0b7d] s).mem = s.mem ∧ (execWords [0x1e7d0b7d] s).regs = s.regs ∧
    (execWords [0x1e7d0b7d] s).status = s.status := by
  rw [effect_1e7d0b7d]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e22c3de (s : Arm64.State) :
    (execWords [0x1e22c3de] s).mem = s.mem ∧ (execWords [0x1e22c3de] s).regs = s.regs ∧
    (execWords [0x1e22c3de] s).status = s.status := by
  rw [effect_1e22c3de]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e7e0b7b (s : Arm64.State) :
    (execWords [0x1e7e0b7b] s).mem = s.mem ∧ (execWords [0x1e7e0b7b] s).regs = s.regs ∧
    (execWords [0x1e7e0b7b] s).status = s.status := by
  rw [effect_1e7e0b7b]; exact ⟨rfl,rfl,rfl⟩

private theorem frame_1e62437b (s : Arm64.State) :
    (execWords [0x1e62437b] s).mem = s.mem ∧ (execWords [0x1e62437b] s).regs = s.regs ∧
    (execWords [0x1e62437b] s).status = s.status := by
  rw [effect_1e62437b]; exact ⟨rfl,rfl,rfl⟩

theorem dot_frame (s : Arm64.State) :
    let t := execWords dotWords s
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status ∧
    (∀ j : BitVec 5, j ≠ 27 → j ≠ 28 → j ≠ 29 → j ≠ 30 → t.readVReg128 j = s.readVReg128 j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [dotWords,standardScalarWords,List.drop,List.take,exec_cons,
    (fun t => (frame_1f5b203c t).1), (fun t => (frame_1f40705c t).1), (fun t => (frame_1f5b20bd t).1), (fun t => (frame_1f5a707c t).1), (fun t => (frame_1f4074dd t).1), (fun t => (frame_1f5b223e t).1), (fun t => (frame_1f5a74fd t).1), (fun t => (frame_1f407a5e t).1), (fun t => (frame_1f5a7a7e t).1), (fun t => (frame_1e7c289c t).1), (fun t => (frame_1f5b22bb t).1), (fun t => (frame_1f406edb t).1), (fun t => (frame_1e7d2a1d t).1), (fun t => (frame_1f5a6efb t).1), (fun t => (frame_1e7b2b1b t).1), (fun t => (frame_1e7e2a9e t).1)]
  · simp only [dotWords,standardScalarWords,List.drop,List.take,exec_cons,
    (fun t => (frame_1f5b203c t).2.1), (fun t => (frame_1f40705c t).2.1), (fun t => (frame_1f5b20bd t).2.1), (fun t => (frame_1f5a707c t).2.1), (fun t => (frame_1f4074dd t).2.1), (fun t => (frame_1f5b223e t).2.1), (fun t => (frame_1f5a74fd t).2.1), (fun t => (frame_1f407a5e t).2.1), (fun t => (frame_1f5a7a7e t).2.1), (fun t => (frame_1e7c289c t).2.1), (fun t => (frame_1f5b22bb t).2.1), (fun t => (frame_1f406edb t).2.1), (fun t => (frame_1e7d2a1d t).2.1), (fun t => (frame_1f5a6efb t).2.1), (fun t => (frame_1e7b2b1b t).2.1), (fun t => (frame_1e7e2a9e t).2.1)]
  · simp only [dotWords,standardScalarWords,List.drop,List.take,exec_cons,
    (fun t => (frame_1f5b203c t).2.2), (fun t => (frame_1f40705c t).2.2), (fun t => (frame_1f5b20bd t).2.2), (fun t => (frame_1f5a707c t).2.2), (fun t => (frame_1f4074dd t).2.2), (fun t => (frame_1f5b223e t).2.2), (fun t => (frame_1f5a74fd t).2.2), (fun t => (frame_1f407a5e t).2.2), (fun t => (frame_1f5a7a7e t).2.2), (fun t => (frame_1e7c289c t).2.2), (fun t => (frame_1f5b22bb t).2.2), (fun t => (frame_1f406edb t).2.2), (fun t => (frame_1e7d2a1d t).2.2), (fun t => (frame_1f5a6efb t).2.2), (fun t => (frame_1e7b2b1b t).2.2), (fun t => (frame_1e7e2a9e t).2.2)]
  · intro j h27 h28 h29 h30
    simp only [dotWords,standardScalarWords,List.drop,List.take,exec_cons,
      read_1f5b203c, read_1f40705c, read_1f5b20bd, read_1f5a707c, read_1f4074dd, read_1f5b223e, read_1f5a74fd, read_1f407a5e, read_1f5a7a7e, read_1e7c289c, read_1f5b22bb, read_1f406edb, read_1e7d2a1d, read_1f5a6efb, read_1e7b2b1b, read_1e7e2a9e, h27,h28,h29,h30,ite_false]

theorem scale_frame (s : Arm64.State) :
    let t := execWords scaleWords s
    t.mem = s.mem ∧ t.regs = s.regs ∧ t.status = s.status ∧
    (∀ j : BitVec 5, j ≠ 27 → j ≠ 28 → j ≠ 29 → j ≠ 30 → t.readVReg128 j = s.readVReg128 j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [scaleWords,standardScalarWords,List.drop,List.take,exec_cons,
    (fun t => (frame_1e62439c t).1), (fun t => (frame_1e6243bd t).1), (fun t => (frame_1e6243de t).1), (fun t => (frame_1e7b193b t).1), (fun t => (frame_1e22c39c t).1), (fun t => (frame_1e7c0b7c t).1), (fun t => (frame_1e22c3bd t).1), (fun t => (frame_1e7d0b7d t).1), (fun t => (frame_1e22c3de t).1), (fun t => (frame_1e7e0b7b t).1), (fun t => (frame_1e62437b t).1)]
  · simp only [scaleWords,standardScalarWords,List.drop,List.take,exec_cons,
    (fun t => (frame_1e62439c t).2.1), (fun t => (frame_1e6243bd t).2.1), (fun t => (frame_1e6243de t).2.1), (fun t => (frame_1e7b193b t).2.1), (fun t => (frame_1e22c39c t).2.1), (fun t => (frame_1e7c0b7c t).2.1), (fun t => (frame_1e22c3bd t).2.1), (fun t => (frame_1e7d0b7d t).2.1), (fun t => (frame_1e22c3de t).2.1), (fun t => (frame_1e7e0b7b t).2.1), (fun t => (frame_1e62437b t).2.1)]
  · simp only [scaleWords,standardScalarWords,List.drop,List.take,exec_cons,
    (fun t => (frame_1e62439c t).2.2), (fun t => (frame_1e6243bd t).2.2), (fun t => (frame_1e6243de t).2.2), (fun t => (frame_1e7b193b t).2.2), (fun t => (frame_1e22c39c t).2.2), (fun t => (frame_1e7c0b7c t).2.2), (fun t => (frame_1e22c3bd t).2.2), (fun t => (frame_1e7d0b7d t).2.2), (fun t => (frame_1e22c3de t).2.2), (fun t => (frame_1e7e0b7b t).2.2), (fun t => (frame_1e62437b t).2.2)]
  · intro j h27 h28 h29 h30
    simp only [scaleWords,standardScalarWords,List.drop,List.take,exec_cons,
      read_1e62439c, read_1e6243bd, read_1e6243de, read_1e7b193b, read_1e22c39c, read_1e7c0b7c, read_1e22c3bd, read_1e7d0b7d, read_1e62439c, read_1e22c3de, read_1e7e0b7b, read_1e62437b, h27,h28,h29,h30,ite_false]

theorem scalar_input_pc (s : Arm64.State) (hr : s.mem.canRead (scalarInputAddr s) 4 = true) :
    (execWords scalarInputWords s).pc = s.pc+12#64 := by
  rw [show scalarInputWords = [0xbc6a793a,0x1e22c35a,0x1e63015b] by decide,
    exec_cons,scalar_load s hr,exec_cons,scalar_widen,scalar_index]
  change s.pc+4#64+4#64+4#64 = _
  bv_omega

private theorem pc_1f5b203c (s : Arm64.State) : (execWords [0x1f5b203c] s).pc = s.pc+4#64 := by
  rw [effect_1f5b203c]; rfl
private theorem pc_1f40705c (s : Arm64.State) : (execWords [0x1f40705c] s).pc = s.pc+4#64 := by
  rw [effect_1f40705c]; rfl
private theorem pc_1f5b20bd (s : Arm64.State) : (execWords [0x1f5b20bd] s).pc = s.pc+4#64 := by
  rw [effect_1f5b20bd]; rfl
private theorem pc_1f5a707c (s : Arm64.State) : (execWords [0x1f5a707c] s).pc = s.pc+4#64 := by
  rw [effect_1f5a707c]; rfl
private theorem pc_1f4074dd (s : Arm64.State) : (execWords [0x1f4074dd] s).pc = s.pc+4#64 := by
  rw [effect_1f4074dd]; rfl
private theorem pc_1f5b223e (s : Arm64.State) : (execWords [0x1f5b223e] s).pc = s.pc+4#64 := by
  rw [effect_1f5b223e]; rfl
private theorem pc_1f5a74fd (s : Arm64.State) : (execWords [0x1f5a74fd] s).pc = s.pc+4#64 := by
  rw [effect_1f5a74fd]; rfl
private theorem pc_1f407a5e (s : Arm64.State) : (execWords [0x1f407a5e] s).pc = s.pc+4#64 := by
  rw [effect_1f407a5e]; rfl
private theorem pc_1f5a7a7e (s : Arm64.State) : (execWords [0x1f5a7a7e] s).pc = s.pc+4#64 := by
  rw [effect_1f5a7a7e]; rfl
private theorem pc_1e7c289c (s : Arm64.State) : (execWords [0x1e7c289c] s).pc = s.pc+4#64 := by
  rw [effect_1e7c289c]; rfl
private theorem pc_1f5b22bb (s : Arm64.State) : (execWords [0x1f5b22bb] s).pc = s.pc+4#64 := by
  rw [effect_1f5b22bb]; rfl
private theorem pc_1f406edb (s : Arm64.State) : (execWords [0x1f406edb] s).pc = s.pc+4#64 := by
  rw [effect_1f406edb]; rfl
private theorem pc_1e7d2a1d (s : Arm64.State) : (execWords [0x1e7d2a1d] s).pc = s.pc+4#64 := by
  rw [effect_1e7d2a1d]; rfl
private theorem pc_1f5a6efb (s : Arm64.State) : (execWords [0x1f5a6efb] s).pc = s.pc+4#64 := by
  rw [effect_1f5a6efb]; rfl
private theorem pc_1e7b2b1b (s : Arm64.State) : (execWords [0x1e7b2b1b] s).pc = s.pc+4#64 := by
  rw [effect_1e7b2b1b]; rfl
private theorem pc_1e7e2a9e (s : Arm64.State) : (execWords [0x1e7e2a9e] s).pc = s.pc+4#64 := by
  rw [effect_1e7e2a9e]; rfl
private theorem pc_1e62439c (s : Arm64.State) : (execWords [0x1e62439c] s).pc = s.pc+4#64 := by
  rw [effect_1e62439c]; rfl
private theorem pc_1e6243bd (s : Arm64.State) : (execWords [0x1e6243bd] s).pc = s.pc+4#64 := by
  rw [effect_1e6243bd]; rfl
private theorem pc_1e6243de (s : Arm64.State) : (execWords [0x1e6243de] s).pc = s.pc+4#64 := by
  rw [effect_1e6243de]; rfl
private theorem pc_1e7b193b (s : Arm64.State) : (execWords [0x1e7b193b] s).pc = s.pc+4#64 := by
  rw [effect_1e7b193b]; rfl
private theorem pc_1e22c39c (s : Arm64.State) : (execWords [0x1e22c39c] s).pc = s.pc+4#64 := by
  rw [effect_1e22c39c]; rfl
private theorem pc_1e7c0b7c (s : Arm64.State) : (execWords [0x1e7c0b7c] s).pc = s.pc+4#64 := by
  rw [effect_1e7c0b7c]; rfl
private theorem pc_1e22c3bd (s : Arm64.State) : (execWords [0x1e22c3bd] s).pc = s.pc+4#64 := by
  rw [effect_1e22c3bd]; rfl
private theorem pc_1e7d0b7d (s : Arm64.State) : (execWords [0x1e7d0b7d] s).pc = s.pc+4#64 := by
  rw [effect_1e7d0b7d]; rfl
private theorem pc_1e22c3de (s : Arm64.State) : (execWords [0x1e22c3de] s).pc = s.pc+4#64 := by
  rw [effect_1e22c3de]; rfl
private theorem pc_1e7e0b7b (s : Arm64.State) : (execWords [0x1e7e0b7b] s).pc = s.pc+4#64 := by
  rw [effect_1e7e0b7b]; rfl
private theorem pc_1e62437b (s : Arm64.State) : (execWords [0x1e62437b] s).pc = s.pc+4#64 := by
  rw [effect_1e62437b]; rfl

theorem dot_pc (s : Arm64.State) : (execWords dotWords s).pc = s.pc+64#64 := by
  simp only [dotWords,standardScalarWords,List.drop,List.take,exec_cons,
    pc_1f5b203c, pc_1f40705c, pc_1f5b20bd, pc_1f5a707c, pc_1f4074dd, pc_1f5b223e, pc_1f5a74fd, pc_1f407a5e, pc_1f5a7a7e, pc_1e7c289c, pc_1f5b22bb, pc_1f406edb, pc_1e7d2a1d, pc_1f5a6efb, pc_1e7b2b1b, pc_1e7e2a9e,BitVec.add_assoc]
  rfl

theorem scale_pc (s : Arm64.State) : (execWords scaleWords s).pc = s.pc+48#64 := by
  simp only [scaleWords,standardScalarWords,List.drop,List.take,exec_cons,
    pc_1e62439c, pc_1e6243bd, pc_1e6243de, pc_1e7b193b, pc_1e22c39c, pc_1e7c0b7c, pc_1e22c3bd, pc_1e7d0b7d, pc_1e22c3de, pc_1e7e0b7b, pc_1e62437b,BitVec.add_assoc]
  rfl

end StereoApprox.Canonical
