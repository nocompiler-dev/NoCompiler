import CanonicalConvertVector
import CanonicalCallerXVector

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem convert_vector_load (s : Arm64.State)
    (h : s.mem.canRead (s.regs.read 0+s.regs.read 15) 16=true) :
    execWords [0x3cef6804] s =
      (s.writeVReg128 4 (s.mem.read128 (s.regs.read 0+s.regs.read 15))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 0+extendVal .W64 (s.regs.read 15) .UXTX 0) 16) then _ else _) = _
  have E (v : BitVec 64) : extendVal .W64 v .UXTX 0=v := by simp [extendVal]
  rw [E,h]
  change (s.writeVReg128 4 (s.mem.read128 (s.regs.read 0+extendVal .W64 (s.regs.read 15) .UXTX 0))).advancePC=_
  rw [E]

theorem convert_vector_load_lane (s : Arm64.State)
    (h : s.mem.canRead (s.regs.read 0+s.regs.read 15) 16=true)
    (i : Nat) (hi : i<8) :
    lane16 ((execWords [0x3cef6804] s).readVReg128 4) i =
      s.mem.read16 (s.regs.read 0+s.regs.read 15+BitVec.ofNat 64 (2*i)) := by
  rw [convert_vector_load s h]
  change lane16 (s.mem.read128 (s.regs.read 0+s.regs.read 15)) i=_
  have H (v : BitVec 128) (j : Nat) :
      lane16 v j=(laneN v 16 j).truncate 16 := by
    unfold lane16
    rw [← getSimdLane_trunc64 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [H,laneN_readLE (read128_readLE _ _) (by decide) (Or.inr rfl),ite_eq_left (show i*(16/8)<16 by omega)]
  rw [show i*(16/8)=2*i by omega,readLE_view2]
  have E (v : BitVec 16) : (BitVec.ofNat 64 v.toNat).truncate 16=v := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  exact E _

theorem convert_vector_store (s : Arm64.State)
    (h0 : s.mem.canWrite (s.regs.read 15) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 15+16#64) 16=true) :
    execWords [0xad001de6] s =
      (s.setMem ((s.mem.write128 (s.regs.read 15) (s.readVReg128 6)).write128
        (s.regs.read 15+16#64) (s.readVReg128 7))).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 15+0#64) 16 && s.mem.canWrite (s.regs.read 15+0#64+16#64) 16) then _ else _) = _
  rw [BitVec.add_zero,h0,h1]
  change (s.setMem ((s.mem.write128 (s.regs.read 15+0#64) (s.readVReg128 6)).write128
    (s.regs.read 15+0#64+16#64) (s.readVReg128 7))).advancePC=_
  rw [BitVec.add_zero]

theorem convert_vector_input_offset : ∀ i : Fin 2593,
    (execWords [0x937f7e0f] ((default : Arm64.State).writeReg64 (.gpr 16) (BitVec.ofNat 64 i.val))).regs.read 15=
      BitVec.ofNat 64 (2*i.val) := by native_decide

theorem convert_vector_input_address (s : Arm64.State) (i : Fin 2593)
    (hi : s.regs.read 16=BitVec.ofNat 64 i.val) :
    (execWords [0x937f7e0f] s).regs.read 15=BitVec.ofNat 64 (2*i.val) := by
  have H (a : Arm64.State) : (execWords [0x937f7e0f] a).regs.read 15=
    (execWords [0x937f7e0f] ((default : Arm64.State).writeReg64 (.gpr 16) (a.regs.read 16))).regs.read 15 := rfl
  rw [H,hi]
  exact convert_vector_input_offset i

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

theorem convert_vector_store_lanes (s : Arm64.State)
    (h0 : s.mem.canWrite (s.regs.read 15) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 15+16#64) 16=true)
    (i : Nat) (hi : i<4) :
    let t := execWords [0xad001de6] s
    t.mem.read32 ((s.regs.read 15)+BitVec.ofNat 64 (4*i))=lane32 (s.readVReg128 6) i ∧
    t.mem.read32 ((s.regs.read 15+16#64)+BitVec.ofNat 64 (4*i))=lane32 (s.readVReg128 7) i := by
  rw [convert_vector_store s h0 h1]
  dsimp only
  change ( (s.mem.write128 (s.regs.read 15) (s.readVReg128 6)).write128
    (s.regs.read 15+16#64) (s.readVReg128 7)).read32 _ = _ ∧
    ( (s.mem.write128 (s.regs.read 15) (s.readVReg128 6)).write128
    (s.regs.read 15+16#64) (s.readVReg128 7)).read32 _ = _
  constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [← readLE_view4,view_write128,view_write128]
  · rw [NoCompiler.Rel.readLE_writeLE_out]
    · rw [readLE_writeLE_in16 _ _ _ (by omega : 4*i+4≤16),lane32_toNat]
    · intro j hj
      have E : s.regs.read 15+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j-(s.regs.read 15+16#64) =
          BitVec.ofNat 64 (4*i+j)-16#64 := by rw [BitVec.ofNat_add]; bv_omega
      rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
      have B : 4*i+j<16 := by omega
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4*i+j<2^64 by omega)]
      omega
  · rw [readLE_writeLE_in16 _ _ _ (by omega : 4*i+4≤16),lane32_toNat]


theorem convert_vector_store_other (s : Arm64.State)
    (h0 : s.mem.canWrite (s.regs.read 15) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 15+16#64) 16=true)
    (p : BitVec 64) (hp : 32≤(p-(s.regs.read 15)).toNat) :
    (execWords [0xad001de6] s).mem.read8 p=s.mem.read8 p := by
  rw [convert_vector_store s h0 h1]
  change view (((s.mem.write128 (s.regs.read 15) (s.readVReg128 6)).write128
    (s.regs.read 15+16#64) (s.readVReg128 7))) p=view s.mem p
  rw [view_write128,view_write128,NoCompiler.writeLE_other,NoCompiler.writeLE_other]
  · omega
  · have E : p-(s.regs.read 15+16#64)=(p-(s.regs.read 15))-16#64 := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have H := (p-(s.regs.read 15)).isLt
    omega


theorem convert_vector_output_address (s : Arm64.State) (i : Fin 2593)
    (h : s.regs.read 16=BitVec.ofNat 64 i.val) :
    execWords [0x8b30c88f] s=(s.writeReg64 (.gpr 15) (s.regs.read 4+BitVec.ofNat 64 (4*i.val))).advancePC := by
  change (s.writeReg64 (.gpr 15) (AddWithCarry64 (s.regs.read 4) (extendVal .W64 (s.regs.read 16) .SXTW 2) false).1).advancePC=_
  have H (a b : BitVec 64) : (AddWithCarry64 a b false).1=a+b := by
    change ((0#65+(b.zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  have E : ∀ j : Fin 2593, extendVal .W64 (BitVec.ofNat 64 j.val) .SXTW 2=BitVec.ofNat 64 (4*j.val) := by native_decide
  rw [H,h,E i]

#print axioms convert_vector_load_lane
#print axioms convert_vector_store_lanes
#print axioms convert_vector_store_other
#print axioms convert_vector_input_address
#print axioms convert_vector_output_address

end StereoApprox.Canonical
