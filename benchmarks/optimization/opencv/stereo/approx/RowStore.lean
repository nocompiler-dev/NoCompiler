import RowBody
import NoCompiler.ISA.AArch64.Rel.VecMem
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound

/-! ST3 writes four interleaved XYZ triples in 48 bytes. -/
namespace StereoApprox.Row
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def xyzChunk (k : BitVec 5) (s : Arm64.State) : BitVec 128 :=
  simdInterleaveChunk true 2#2 3 5#5 s.readVReg128 k

def xyzPacked (s : Arm64.State) : BitVec 384 := xyzChunk 7 s ++ xyzChunk 6 s ++ xyzChunk 5 s

def storedXYZ (s : Arm64.State) : Arm64.Memory :=
  simdStoreRegs .Q128 (fun k => xyzChunk k s) 3 5#5 (s.regs.read 12) s.mem

/-- The actual ST3 {v5.4s,v6.4s,v7.4s},[x12],#48 instruction. -/
theorem vector_store_effect (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 12) 48 = true) :
    execWords [0x4c9f4985] s = ((s.setMem (storedXYZ s)).writeReg64 (.gpr 12) (s.regs.read 12+48#64)).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 12) 48) then s.setStatus (.Exception "permission fault") else
    ((s.setMem (storedXYZ s)).writeReg64 (.gpr 12) (s.regs.read 12+48#64)).advancePC) = _
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]

/-- ST3 writes three contiguous 128-bit chunks. -/
theorem store_view (s : Arm64.State) :
    view (storedXYZ s) = writeLE (writeLE (writeLE (view s.mem) (s.regs.read 12) (xyzChunk 5 s).toNat 16)
      (s.regs.read 12 + 16#64) (xyzChunk 6 s).toNat 16)
      (s.regs.read 12 + 32#64) (xyzChunk 7 s).toNat 16 := by
  change view (((s.mem.write128 (s.regs.read 12) (xyzChunk 5 s)).write128
    (s.regs.read 12 + 16#64) (xyzChunk 6 s)).write128 (s.regs.read 12 + 16#64 + 16#64) (xyzChunk 7 s)) = _
  rw [view_write128, view_write128, view_write128, BitVec.add_assoc]
  rfl

/-- The little-endian read-after-write lemma is valid for a 16-byte vector
store as well as the scalar widths used by the ordinary relational checker. -/
private theorem readLE_writeLE_in16 (M : NoCompiler.Rel.Mem) (b : Word) (V : Nat) {k : Nat} (hk : k+4 ≤ 16) :
    readLE (writeLE M b V 16) (b + BitVec.ofNat 64 k) 4 = (V / 256^k) % 256^4 := by
  apply NoCompiler.Rel.readLE_of_bytes
  intro i hi
  rw [Machine.Bytes.writeLE_apply _ _ _ (by decide)]
  have e : (b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - b).toNat = k+i := by
    have h : b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - b = BitVec.ofNat 64 (k+i) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [h]; simp; omega
  rw [e, ite_eq_left (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- An element of a stored chunk is exactly the corresponding XYZ register lane. -/
theorem chunk_lane (s : Arm64.State) (k j : Nat) (hk : k < 3) (hj : j < 4) :
    lane32 (xyzChunk (5#5 + BitVec.ofNat 5 k) s) j =
    lane32 (s.readVReg128 (5#5 + BitVec.ofNat 5 ((k*4+j)%3))) ((k*4+j)/3) := by
  have hdelta : (5#5 + BitVec.ofNat 5 k - 5#5).toNat = k := by
    rw [show 5#5 + BitVec.ofNat 5 k - 5#5 = BitVec.ofNat 5 k by bv_omega]
    simp [Nat.mod_eq_of_lt (show k < 32 by omega)]
  unfold xyzChunk simdInterleaveChunk
  rw [hdelta]
  let g : Nat → BitVec 128 := fun i => getSimdLane (s.readVReg128 (5#5 + BitVec.ofNat 5 ((k*4+i)%3))) 32 ((k*4+i)/3)
  change lane32 ((List.range 4).foldl (fun acc i => acc ||| (g i <<< (i*32))) 0#128) j = _
  rw [List.range_eq_range', fold_pack' 32 g (by intro i; unfold g getSimdLane; simp [BitVec.and_assoc, show 4294967295#128 &&& lmask 32 = 4294967295#128 by decide])]
  unfold lane32
  rw [getSimdLane_trunc32, laneN_pack (by decide) (by decide) _ (by decide), ite_eq_left hj]
  unfold g
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem outside_chunk (a : BitVec 64) (i j : Nat) (hi : i < 48) (hj : j < 48)
    (h : i < j ∨ j+16 ≤ i) :
    16 ≤ (a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 j)).toNat := by
  have he : a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 j) = BitVec.ofNat 64 i - BitVec.ofNat 64 j := by bv_omega
  rw [he, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem lane32_toNat (v : BitVec 128) (j : Nat) :
    (lane32 v j).toNat = (v.toNat / 256^(4*j)) % 256^4 := by
  unfold lane32
  rw [getSimdLane_trunc32]
  unfold laneN
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show 32*j = 8*(4*j) by omega, Nat.pow_mul]
  have h := Nat.mod_lt (v.toNat / 256^(4*j)) (by decide : 0 < 2^32)
  change ((v.toNat / 256^(4*j) % 2^32) % 2^64) % 2^32 = _
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256^(4*j) % 2^32 < 2^64), Nat.mod_mod]

/-- Each output word reads back the corresponding lane of its ST3 chunk. -/
theorem read_stored_chunk (s : Arm64.State) (k j : Nat) (hk : k < 3) (hj : j < 4) :
    (storedXYZ s).read32 (s.regs.read 12 + BitVec.ofNat 64 (16*k+4*j)) =
      lane32 (xyzChunk (5#5+BitVec.ofNat 5 k) s) j := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view4, store_view]
  have hj4 : 4*j+4 ≤ 16 := by omega
  have haddr (a : BitVec 64) (n i : Nat) : a + BitVec.ofNat 64 n + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (n+i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcase : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · simp only [Nat.mul_zero, Nat.zero_add]
    rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [NoCompiler.Rel.readLE_writeLE_out]
      · rw [readLE_writeLE_in16 _ _ _ hj4]
        change _ = (lane32 (xyzChunk 5 s) j).toNat
        rw [lane32_toNat]
      · intro i hi
        rw [haddr]
        exact outside_chunk _ _ 16 (by omega) (by decide) (by omega)
    · intro i hi
      rw [haddr]
      exact outside_chunk _ _ 32 (by omega) (by decide) (by omega)
  · simp only [Nat.mul_one]
    rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [← haddr (s.regs.read 12) 16 (4*j), readLE_writeLE_in16 _ _ _ hj4]
      change _ = (lane32 (xyzChunk 6 s) j).toNat
      rw [lane32_toNat]
    · intro i hi
      rw [haddr]
      exact outside_chunk _ _ 32 (by omega) (by decide) (by omega)
  · rw [show 16*2 = 32 by decide, ← haddr (s.regs.read 12) 32 (4*j), readLE_writeLE_in16 _ _ _ hj4]
    change _ = (lane32 (xyzChunk 7 s) j).toNat
    rw [lane32_toNat]

/-- The exact layout of ST3 is XYZXYZXYZXYZ, with four bytes per coordinate. -/
theorem read_stored_xyz (s : Arm64.State) (i c : Nat) (hi : i < 4) (hc : c < 3) :
    (storedXYZ s).read32 (s.regs.read 12 + BitVec.ofNat 64 (12*i+4*c)) =
      lane32 (s.readVReg128 (5#5 + BitVec.ofNat 5 c)) i := by
  let p := 3*i+c
  let k := p/4
  let j := p%4
  have hk : k < 3 := by dsimp [k,p]; omega
  have hj : j < 4 := by dsimp [j]; omega
  have he : 16*k+4*j = 12*i+4*c := by dsimp [k,j,p]; omega
  have hidx : k*4+j = 3*i+c := by dsimp [k,j,p]; omega
  rw [← he, read_stored_chunk s k j hk hj, chunk_lane s k j hk hj, hidx]
  have hm : (3*i+c)%3 = c := by omega
  have hd : (3*i+c)/3 = i := by omega
  rw [hm,hd]

/-- ST3 does not disturb any byte outside the 48-byte modular output interval. -/
theorem store_other_byte (s : Arm64.State) (a : BitVec 64)
    (h : 48 ≤ (a - s.regs.read 12).toNat) : (storedXYZ s).read8 a = s.mem.read8 a := by
  have hz := congrFun (store_view s) a
  change (storedXYZ s).read8 a = _ at hz
  rw [hz]
  rw [Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right ?_]
  · rw [Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right ?_]
    · rw [Machine.Bytes.writeLE_apply _ _ _ (by decide), ite_eq_right (by omega)]
      rfl
    · have he : a - (s.regs.read 12 + 16#64) = (a - s.regs.read 12) - 16#64 := by bv_omega
      rw [he, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := (a - s.regs.read 12).isLt; omega
  · have he : a - (s.regs.read 12 + 32#64) = (a - s.regs.read 12) - 32#64 := by bv_omega
    rw [he, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := (a - s.regs.read 12).isLt; omega

end StereoApprox.Row
