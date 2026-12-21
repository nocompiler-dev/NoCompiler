import RowStore
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store
import CanonicalVectorInput

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def standardVecChunk (s : Arm64.State) (k : BitVec 5) := simdInterleaveChunk false 2#2 3 26#5 s.readVReg128 k

def standardVectorStored (s : Arm64.State) : Arm64.Memory :=
  simdStoreRegs .D64 (standardVecChunk s) 3 26#5 (s.regs.read 11) s.mem

/-- Actual reference ST3 writes two interleaved XYZ pixels in 24 bytes. -/
theorem standard_vector_store (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 11) 24 = true) :
    execWords [0x0c9f497a] s = ((s.setMem (standardVectorStored s)).writeReg64 (.gpr 11) (s.regs.read 11+24#64)).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 11) 24) then s.setStatus (.Exception "permission fault") else
    ((s.setMem (standardVectorStored s)).writeReg64 (.gpr 11) (s.regs.read 11+24#64)).advancePC) = _
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]

theorem standard_vector_store_frame (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 11) 24 = true) :
    let t := execWords [0x0c9f497a] s
    t.mem = standardVectorStored s ∧ t.regs = s.regs.write 11 (s.regs.read 11+24#64) ∧
    t.status = s.status ∧ t.pc = s.pc+4#64 ∧ t.vregs = s.vregs := by
  rw [standard_vector_store s h]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem standard_vector_store_sp (s : Arm64.State)
    (h : s.mem.canWrite (s.regs.read 11) 24=true) :
    (execWords [0x0c9f497a] s).sp=s.sp := by
  rw [standard_vector_store s h]
  rfl

private theorem standard_simd_store_mono (rd : BitVec 5 → BitVec 128) (n : Nat)
    (r : BitVec 5) (a : BitVec 64) (m : Arm64.Memory) :
    NoCompiler.ISA.AArch64.Typed.MemMono m (simdStoreRegs .D64 rd n r a m) := by
  induction n generalizing r a m with
  | zero => exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
  | succ n ih =>
    exact (NoCompiler.ISA.AArch64.Typed.memMono_writeSized m .X64 a ((rd r).truncate 64)).trans
      (ih (r+1#5) (a+8#64) (m.write64 a ((rd r).truncate 64)))

theorem standard_vector_store_mono (s : Arm64.State) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (standardVectorStored s) :=
  standard_simd_store_mono _ 3 26 _ _

/-- The two-lane ST3 chunk has two scalar words in the same register/pixel
order as the four-lane ST3 of the specialized function. -/
theorem standard_chunk_lane (s : Arm64.State) (k j : Nat) (hk : k < 3) (hj : j < 2) :
    lane32 (standardVecChunk s (26#5+BitVec.ofNat 5 k)) j =
      lane32 (s.readVReg128 (26#5+BitVec.ofNat 5 ((k*2+j)%3))) ((k*2+j)/3) := by
  have hdelta : (26#5+BitVec.ofNat 5 k-26#5).toNat = k := by
    rw [show 26#5+BitVec.ofNat 5 k-26#5 = BitVec.ofNat 5 k by bv_omega]
    simp [Nat.mod_eq_of_lt (show k < 32 by omega)]
  unfold standardVecChunk simdInterleaveChunk
  rw [hdelta]
  let g : Nat → BitVec 128 := fun i => getSimdLane (s.readVReg128 (26#5+BitVec.ofNat 5 ((k*2+i)%3))) 32 ((k*2+i)/3)
  change lane32 ((List.range 2).foldl (fun acc i => acc ||| (g i <<< (i*32))) 0#128) j = _
  rw [List.range_eq_range',fold_pack' 32 g (by intro i; unfold g getSimdLane; simp [BitVec.and_assoc,show 4294967295#128 &&& lmask 32 = 4294967295#128 by decide])]
  unfold lane32
  rw [getSimdLane_trunc32,laneN_pack (by decide) (by decide) _ (by decide),ite_eq_left hj]
  unfold g
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

private theorem addr_offsets (a : BitVec 64) (i j : Nat) : a+BitVec.ofNat 64 i+BitVec.ofNat 64 j = a+BitVec.ofNat 64 (i+j) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]

private theorem outside_chunk (a : BitVec 64) (i j : Nat) (hi : i < 24) (hj : j < 24)
    (h : i<j ∨ j+8≤i) : 8 ≤ (a+BitVec.ofNat 64 i-(a+BitVec.ofNat 64 j)).toNat := by
  have he : a+BitVec.ofNat 64 i-(a+BitVec.ofNat 64 j) = BitVec.ofNat 64 i-BitVec.ofNat 64 j := by bv_omega
  rw [he,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega

private theorem view64 (m : Arm64.Memory) (a : Word) (v : BitVec 64) : view (m.write64 a v) = writeLE (view m) a v.toNat 8 := by
  exact view_writeSized m .X64 a v

private theorem standard_store_view (s : Arm64.State) :
    view (standardVectorStored s) = writeLE (writeLE (writeLE (view s.mem) (s.regs.read 11) ((standardVecChunk s 26).truncate 64).toNat 8)
      (s.regs.read 11+8#64) ((standardVecChunk s 27).truncate 64).toNat 8)
      (s.regs.read 11+16#64) ((standardVecChunk s 28).truncate 64).toNat 8 := by
  change view (((s.mem.write64 (s.regs.read 11) ((standardVecChunk s 26).truncate 64)).write64
    (s.regs.read 11+8#64) ((standardVecChunk s 27).truncate 64)).write64
    (s.regs.read 11+8#64+8#64) ((standardVecChunk s 28).truncate 64)) = _
  rw [view64,view64,view64,BitVec.add_assoc]; rfl

/-- Each of the six 32-bit memory words is the corresponding ST3 chunk lane. -/
theorem standard_vector_chunk_read (s : Arm64.State) (k j : Nat) (hk : k < 3) (hj : j < 2) :
    (standardVectorStored s).read32 (s.regs.read 11+BitVec.ofNat 64 (8*k+4*j)) =
      lane32 (standardVecChunk s (26#5+BitVec.ofNat 5 k)) j := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view4,standard_store_view]
  have hj4 : 4*j+4 ≤ 8 := by omega
  have hword (v : BitVec 128) : (v.truncate 64).toNat / 256^(4*j) % 256^4 = (lane32 v j).toNat := by
    rw [lane32_toNat,BitVec.toNat_setWidth]
    have hc : j=0 ∨ j=1 := by omega
    rcases hc with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.pow_zero,Nat.div_one] <;> omega
  have hc : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hc with rfl|rfl|rfl
  · simp only [Nat.mul_zero,Nat.zero_add]
    rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [NoCompiler.Rel.readLE_writeLE_out]
      · rw [NoCompiler.Rel.readLE_writeLE_in _ _ _ hj4 (by decide)]
        exact hword _
      · intro i hi; rw [addr_offsets]; exact outside_chunk _ _ _ (by omega) (by decide) (by omega)
    · intro i hi; rw [addr_offsets]; exact outside_chunk _ _ _ (by omega) (by decide) (by omega)
  · simp only [Nat.mul_one]
    rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [show s.regs.read 11+BitVec.ofNat 64 (8+4*j) = s.regs.read 11+8#64+BitVec.ofNat 64 (4*j) by rw [addr_offsets]]
      rw [NoCompiler.Rel.readLE_writeLE_in _ _ _ hj4 (by decide)]
      exact hword _
    · intro i hi; rw [addr_offsets]; exact outside_chunk _ _ _ (by omega) (by decide) (by omega)
  · rw [show s.regs.read 11+BitVec.ofNat 64 (8*2+4*j) = s.regs.read 11+16#64+BitVec.ofNat 64 (4*j) by rw [addr_offsets]]
    rw [NoCompiler.Rel.readLE_writeLE_in _ _ _ hj4 (by decide)]
    exact hword _

theorem standard_vector_readback (s : Arm64.State) (i c : Nat) (hi : i < 2) (hc : c < 3) :
    (standardVectorStored s).read32 (s.regs.read 11+BitVec.ofNat 64 (12*i+4*c)) =
      lane32 (s.readVReg128 (26#5+BitVec.ofNat 5 c)) i := by
  let p := 3*i+c
  let k := p/2
  let j := p%2
  have hk : k<3 := by dsimp [k,p]; omega
  have hj : j<2 := by dsimp [j]; omega
  have he : 8*k+4*j=12*i+4*c := by dsimp [k,j,p]; omega
  have hidx : k*2+j=3*i+c := by dsimp [k,j,p]; omega
  rw [← he,standard_vector_chunk_read s k j hk hj,standard_chunk_lane s k j hk hj,hidx]
  rw [show (3*i+c)%3=c by omega,show (3*i+c)/3=i by omega]

theorem standard_vector_other (s : Arm64.State) (a : BitVec 64)
    (h : 24 ≤ (a-s.regs.read 11).toNat) : (standardVectorStored s).read8 a = s.mem.read8 a := by
  have hz := congrFun (standard_store_view s) a
  change (standardVectorStored s).read8 a = _ at hz
  rw [hz]
  rw [Machine.Bytes.writeLE_apply _ _ _ (by decide),ite_eq_right ?_]
  · rw [Machine.Bytes.writeLE_apply _ _ _ (by decide),ite_eq_right ?_]
    · rw [Machine.Bytes.writeLE_apply _ _ _ (by decide),ite_eq_right (by omega)]; rfl
    · have he : a-(s.regs.read 11+8#64) = (a-s.regs.read 11)-8#64 := by bv_omega
      rw [he,BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := (a-s.regs.read 11).isLt; omega
  · have he : a-(s.regs.read 11+16#64) = (a-s.regs.read 11)-16#64 := by bv_omega
    rw [he,BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := (a-s.regs.read 11).isLt; omega

end StereoApprox.Canonical
