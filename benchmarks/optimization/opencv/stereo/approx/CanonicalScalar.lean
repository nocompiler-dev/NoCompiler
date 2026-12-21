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

end StereoApprox.Canonical
