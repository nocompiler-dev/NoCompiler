import NoCompiler.ISA.AArch64.Rel.SoundVecInterp
import Std.Tactic.BVDecide

/-! Connect the lane primitives of the compiled byte recurrence to NoCompiler's
AArch64 evaluator. The decoded words below are from the measured ELF's
`implByte` forward body. This is a local lane proof, with vector shuffles,
register bindings, loop invariants and memory traffic outside its statement. -/
namespace StereoMachineLanes
open Arm64 NoCompiler.ISA.AArch64.Rel

-- Actual UMIN and UQADD instruction words from the measured forward path.
theorem decoded_min : Arm64.decode 0x6e356e31#32 =
    some (.simdThreeSame true true 0#2 21#5 13#5 17#5 17#5) := by decide +kernel

theorem decoded_sat : Arm64.decode 0x6e380e31#32 =
    some (.simdThreeSame true true 0#2 24#5 1#5 17#5 17#5) := by decide +kernel

private theorem byteUInt (a : BitVec 8) : simdLaneUInt 8 (a.zeroExtend 128) = (a.toNat : Int) := by
  have h : a.zeroExtend 128 &&& 255#128 = a.zeroExtend 128 := by bv_decide
  unfold simdLaneUInt
  change Int.ofNat (a.zeroExtend 128 &&& 255#128).toNat = _
  rw [h, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  rfl

/-- The UQADD lane semantically saturates to the mathematical unsigned sum. -/
theorem uqadd_lane (a b : BitVec 8) :
    (vlaneR 12 8 0 (a.zeroExtend 128) (b.zeroExtend 128)).toNat =
      min (a.toNat+b.toNat) 255 := by
  change (aslUnsignedSat 8 (simdLaneUInt 8 (a.zeroExtend 128) + simdLaneUInt 8 (b.zeroExtend 128))).toNat = _
  rw [byteUInt, byteUInt]
  change (aslUnsignedSat 8 (Int.ofNat (a.toNat+b.toNat))).toNat = _
  rw [usat_nat]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- UMIN is the exact unsigned minimum on all byte inputs. -/
theorem umin_lane (a b : BitVec 8) :
    (vlaneR 18 8 0 (a.zeroExtend 128) (b.zeroExtend 128)).toNat = min a.toNat b.toNat := by
  change (intToSimdLane 8 (min (simdLaneUInt 8 (a.zeroExtend 128)) (simdLaneUInt 8 (b.zeroExtend 128)))).toNat = _
  rw [byteUInt, byteUInt]
  change (intToSimdLane 8 (min (Int.ofNat a.toNat) (Int.ofNat b.toNat))).toNat = _
  rw [int_ofNat_min, intLane_nat (by decide)]
  have ha:=a.isLt
  have hb:=b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end StereoMachineLanes

namespace StereoMachineLanes
open Arm64 NoCompiler.ISA.AArch64.Rel

private def sat8 (a b : BitVec 8) : BitVec 8 :=
  let sum := a.zeroExtend 9 + b.zeroExtend 9
  if sum > 255 then 255 else sum.truncate 8

private theorem sat8_nat (a b : BitVec 8) : (sat8 a b).toNat = min (a.toNat+b.toNat) 255 := by
  have ha:=a.isLt
  have hb:=b.isLt
  have hsum : (a.zeroExtend 9+b.zeroExtend 9).toNat = a.toNat+b.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
  unfold sat8
  dsimp only
  split
  · rename_i h
    simp only [GT.gt, BitVec.lt_def, hsum] at h
    change 255 < a.toNat+b.toNat at h
    change 255 = min (a.toNat+b.toNat) 255
    omega
  · rename_i h
    simp only [GT.gt, BitVec.lt_def, hsum] at h
    change ¬ 255 < a.toNat+b.toNat at h
    rw [BitVec.toNat_setWidth, hsum]
    omega

private def machineSat (a b : BitVec 8) : BitVec 8 :=
  (vlaneR 12 8 0 (a.zeroExtend 128) (b.zeroExtend 128)).truncate 8
private def machineMin (a b : BitVec 8) : BitVec 8 :=
  (vlaneR 18 8 0 (a.zeroExtend 128) (b.zeroExtend 128)).truncate 8

private theorem machineSat_eq (a b : BitVec 8) : machineSat a b = sat8 a b := by
  apply BitVec.eq_of_toNat_eq
  unfold machineSat
  rw [BitVec.toNat_setWidth, uqadd_lane, sat8_nat]
  omega

private theorem machineMin_eq (a b : BitVec 8) : machineMin a b = (if a < b then a else b) := by
  apply BitVec.eq_of_toNat_eq
  unfold machineMin
  rw [BitVec.toNat_setWidth, umin_lane]
  have ha:=a.isLt
  have hb:=b.isLt
  split <;> rename_i h <;> rw [BitVec.lt_def] at h <;> omega

/-- The machine lane semantics of the two saturating adds, three unsigned
minima, and modular subtraction/addition implement a bounded widened update.
The proof is conditional on neighbor/lane ranges and the provided minimum. -/
theorem machine_byte_update (c a b n m : BitVec 8)
    (hc : c ≤ 195) (ha : a ≤ 245) (hm : m ≤ a) (hb : m ≤ b) (hn : m ≤ n) :
    let result := c + (machineMin (machineMin a (machineSat m 50))
      (machineSat (machineMin b n) 13) - m)
    let aw := a.zeroExtend 16
    let bw := b.zeroExtend 16
    let nw := n.zeroExtend 16
    let mw := m.zeroExtend 16
    let min16 (x y : BitVec 16) := if x < y then x else y
    result.zeroExtend 16 = c.zeroExtend 16 +
      (min16 (min16 aw (mw+50)) (min16 bw nw+13) - mw) ∧ result ≤ 245 := by
  dsimp
  simp only [machineSat_eq, machineMin_eq]
  unfold sat8
  dsimp only
  bv_decide

end StereoMachineLanes

namespace StereoMachineLanes
open Arm64 NoCompiler.ISA.AArch64.Rel

-- The actual narrow shifts used for the fused conversion, and the modular
-- byte operations at the tail of the left/top lane recurrence.
theorem decoded_narrow_low : Arm64.decode 0x2f0c84f2#32 =
    some (.simdImmShift false true 1#4 4#3 16#5 7#5 18#5) := by decide +kernel

theorem decoded_narrow_high : Arm64.decode 0x6f0c8692#32 =
    some (.simdImmShift true true 1#4 4#3 16#5 20#5 18#5) := by decide +kernel

theorem decoded_sub : Arm64.decode 0x6e218631#32 =
    some (.simdThreeSame true true 0#2 1#5 16#5 17#5 17#5) := by decide +kernel

theorem decoded_add : Arm64.decode 0x4e328632#32 =
    some (.simdThreeSame true false 0#2 18#5 16#5 17#5 18#5) := by decide +kernel

/-- On the raw cost-volume contract the actual signed narrowing operation
is exact floor quantization, with no sign overflow or saturation. -/
theorem machine_quantize (raw : BitVec 16) (hlo : 800 ≤ raw.toNat) (hhi : raw.toNat ≤ 3925) :
    let biased := raw-800#16
    (vlaneR 5 8 4 (biased.zeroExtend 128) 0).toNat = (raw.toNat-800)/16 ∧
    (vlaneR 5 8 4 (biased.zeroExtend 128) 0).toNat ≤ 195 := by
  dsimp
  let b := raw-800#16
  have hnat : b.toNat = raw.toNat-800 := by
    unfold b
    rw [BitVec.toNat_sub]
    change (65536-800+raw.toNat)%65536 = _
    omega
  have hsmall : b.toNat ≤ 3125 := by omega
  have hz : b.zeroExtend 128 = (b.zeroExtend 64).zeroExtend 128 := by bv_decide
  have hsigned : simdLaneSInt 16 (b.zeroExtend 128) = Int.ofNat b.toNat := by
    rw [hz, sint_zext _ (e:=16) (by decide)]
    simp only [BitVec.toNat_setWidth]
    have hmod64 : b.toNat % 2^64 = b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod64]
    have hmod16 : b.toNat % 2^16 = b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod16]
    have hno : ¬ (2^15 ≤ b.toNat) := by omega
    rw [ite_eq_right hno]
    simp only [Int.ofNat_eq_natCast]
    omega
  change (aslUnsignedSat 8 (aslRShr (simdLaneSInt 16 (b.zeroExtend 128)) 4 false)).toNat = _ ∧ _
  have hvalue : (vlaneR 5 8 4 (b.zeroExtend 128) 0).toNat = b.toNat/16 := by
    change (aslUnsignedSat 8 (aslRShr (simdLaneSInt 16 (b.zeroExtend 128)) 4 false)).toNat = _
    rw [hsigned, rshr_nat, usat_nat]
    change (BitVec.ofNat 128 (min (b.toNat/16) 255)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  change (vlaneR 5 8 4 (b.zeroExtend 128) 0).toNat = _ ∧ (vlaneR 5 8 4 (b.zeroExtend 128) 0).toNat ≤ _
  rw [hvalue, hnat]
  omega

end StereoMachineLanes

#print axioms StereoMachineLanes.decoded_min
#print axioms StereoMachineLanes.decoded_sat
#print axioms StereoMachineLanes.machine_byte_update
#print axioms StereoMachineLanes.machine_quantize
