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

def convertBlockWords := convertVectorEntryWords.drop 1++convertVectorWords++convertVectorStoreWords

def convertBlockIn (s : Arm64.State) (i : Nat) := s.regs.read 0+BitVec.ofNat 64 (2*i)
def convertBlockOut (s : Arm64.State) (i : Nat) := s.regs.read 4+BitVec.ofNat 64 (4*i)

private theorem convert_block_cut (s a b c d t : Arm64.State)
    (ha : a=execWords [0x937f7e0f] s) (hb : b=execWords [0x3cef6804] a)
    (hc : c=execWords convertVectorWords b) (hd : d=execWords [0x8b30c88f] c)
    (ht : t=execWords [0xad001de6] d)
    (i : Fin 2593) (src : Nat → Fin 65536) (pc : s.pc=0x1415d0)
    (index : s.regs.read 16=BitVec.ofNat 64 i.val)
    (hr : s.mem.canRead (convertBlockIn s i.val) 16=true)
    (values : ∀ j<8, s.mem.read16 (convertBlockIn s i.val+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val)
    (scale : lane32 (s.readVReg128 0) 0=0x3d800000)
    (bias : ∀ j<4, lane32 (s.readVReg128 2) j=0)
    (hw0 : s.mem.canWrite (convertBlockOut s i.val) 16=true)
    (hw1 : s.mem.canWrite (convertBlockOut s i.val+16#64) 16=true) :
    (∀ j<8, t.mem.read32 (convertBlockOut s i.val+BitVec.ofNat 64 (4*j))=
      disparity32 (BitVec.ofNat 16 (src j).val)) ∧
    (∀ p, 32≤(p-convertBlockOut s i.val).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x141600 ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠15 → t.regs.read r=s.regs.read r) ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 ∨ r=3 → t.readVReg128 r=s.readVReg128 r) ∧
    t.mem=(s.mem.write128 (convertBlockOut s i.val) (c.readVReg128 6)).write128
      (convertBlockOut s i.val+16#64) (c.readVReg128 7) := by
  have A : a.mem=s.mem ∧ a.status=s.status ∧ a.sp=s.sp ∧ a.pc=s.pc+4#64 ∧
      (∀ r : BitVec 5, r≠15 → a.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, a.readVReg128 r=s.readVReg128 r) ∧ a.regs.read 15=BitVec.ofNat 64 (2*i.val) := by
    rw [ha]
    refine ⟨rfl,rfl,rfl,rfl,?_,fun _ => rfl,convert_vector_input_address s i index⟩
    intro r hr
    change (if r=15 then _ else s.regs.read r)=_
    rw [ite_eq_right hr]
  have In : a.regs.read 0+a.regs.read 15=convertBlockIn s i.val := by
    rw [A.2.2.2.2.1 0 (by decide),A.2.2.2.2.2.2]; rfl
  have H : a.mem.canRead (a.regs.read 0+a.regs.read 15) 16=true := by rw [A.1,In]; exact hr
  have B : b=(a.writeVReg128 4 (a.mem.read128 (a.regs.read 0+a.regs.read 15))).advancePC := by
    rw [hb]; exact convert_vector_load a H
  have Inputs (j : Nat) (hj : j<8) : lane16 (b.readVReg128 4) j=BitVec.ofNat 16 (src j).val := by
    rw [hb,convert_vector_load_lane a H j hj,In,A.1]
    exact values j hj
  have CV : c.mem=b.mem ∧ c.regs=b.regs ∧ c.status=b.status ∧ c.sp=b.sp ∧ c.pc=b.pc+32#64 ∧
      (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 ∨ r=3 → c.readVReg128 r=b.readVReg128 r) := by
    rw [hc]; exact convert_vector_frame b
  have CI : c.regs.read 16=BitVec.ofNat 64 i.val := by
    rw [CV.2.1,B]; exact (A.2.2.2.2.1 16 (by decide)).trans index
  have D : d=(c.writeReg64 (.gpr 15) (c.regs.read 4+BitVec.ofNat 64 (4*i.val))).advancePC := by
    rw [hd]; exact convert_vector_output_address c i CI
  have O : d.regs.read 15=convertBlockOut s i.val := by
    rw [D]; change c.regs.read 4+BitVec.ofNat 64 (4*i.val)=_
    rw [CV.2.1,B]; change a.regs.read 4+BitVec.ofNat 64 (4*i.val)=_
    rw [A.2.2.2.2.1 4 (by decide)]; rfl
  have M : d.mem=s.mem := by rw [D]; change c.mem=_; rw [CV.1,B]; exact A.1
  have H0 : d.mem.canWrite (d.regs.read 15) 16=true := by rw [M,O]; exact hw0
  have H1 : d.mem.canWrite (d.regs.read 15+16#64) 16=true := by rw [M,O]; exact hw1
  have T : t=(d.setMem ((d.mem.write128 (d.regs.read 15) (d.readVReg128 6)).write128
        (d.regs.read 15+16#64) (d.readVReg128 7))).advancePC := by
    rw [ht]; exact convert_vector_store d H0 H1
  have R (j : Nat) (hj : j<4) :
      lane32 (c.readVReg128 6) j=disparity32 (BitVec.ofNat 16 (src j).val) ∧
      lane32 (c.readVReg128 7) j=disparity32 (BitVec.ofNat 16 (src (j+4)).val) := by
    rw [hc]
    exact convert_vector_arithmetic b src Inputs
      (by rw [B]; change lane32 (a.readVReg128 0) 0=_; rw [A.2.2.2.2.2.1 0]; exact scale)
      (fun k hk => by rw [B]; change lane32 (a.readVReg128 2) k=_; rw [A.2.2.2.2.2.1 2]; exact bias k hk) j hj
  have Mem : t.mem=(s.mem.write128 (convertBlockOut s i.val) (c.readVReg128 6)).write128
      (convertBlockOut s i.val+16#64) (c.readVReg128 7) := by
    rw [T]; change (d.mem.write128 (d.regs.read 15) (d.readVReg128 6)).write128 (d.regs.read 15+16#64) (d.readVReg128 7)=_
    rw [M,O,D]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,Mem⟩
  · intro j hj
    rw [ht]
    by_cases h : j<4
    · rw [← O]
      exact (convert_vector_store_lanes d H0 H1 j h).1.trans (by rw [D]; exact (R j h).1)
    · have h4 : j-4<4 := by omega
      have E : convertBlockOut s i.val+BitVec.ofNat 64 (4*j)=d.regs.read 15+16#64+BitVec.ofNat 64 (4*(j-4)) := by
        rw [O,show 4*j=16+4*(j-4) by omega,BitVec.ofNat_add,BitVec.add_assoc]
      rw [E,(convert_vector_store_lanes d H0 H1 (j-4) h4).2,D]
      exact (R (j-4) h4).2.trans (by rw [show j-4+4=j by omega])
  · intro p hp
    rw [ht]
    exact (convert_vector_store_other d H0 H1 p (by rw [O]; exact hp)).trans (congrArg (fun m => m.read8 p) M)
  · rw [T,D]; change c.pc+4#64+4#64=_
    rw [CV.2.2.2.2.1,B]; change a.pc+4#64+32#64+4#64+4#64=_
    rw [A.2.2.2.1,pc]; decide
  · rw [T,D]; change c.status=_
    rw [CV.2.2.1,B]; exact A.2.1
  · intro r hr
    rw [T,D]; change (if r=15 then _ else c.regs.read r)=_
    rw [ite_eq_right hr,CV.2.1,B]; exact A.2.2.2.2.1 r hr
  · rw [T,D]; change c.sp=_
    rw [CV.2.2.2.1,B]; exact A.2.2.1
  · intro r r0
    rw [T,D]; change c.readVReg128 r=_
    rw [CV.2.2.2.2.2 r r0,B]
    have E : r≠4 := by rcases r0 with rfl|rfl|rfl|rfl <;> decide
    change (if r=4 then _ else a.readVReg128 r)=_
    rw [ite_eq_right E,A.2.2.2.2.2.1 r]

#print axioms convert_block_cut

theorem convert_vector_block (s : Arm64.State)
    (i : Fin 2593) (src : Nat → Fin 65536) (pc : s.pc=0x1415d0)
    (index : s.regs.read 16=BitVec.ofNat 64 i.val)
    (hr : s.mem.canRead (convertBlockIn s i.val) 16=true)
    (values : ∀ j<8, s.mem.read16 (convertBlockIn s i.val+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val)
    (scale : lane32 (s.readVReg128 0) 0=0x3d800000)
    (bias : ∀ j<4, lane32 (s.readVReg128 2) j=0)
    (hw0 : s.mem.canWrite (convertBlockOut s i.val) 16=true)
    (hw1 : s.mem.canWrite (convertBlockOut s i.val+16#64) 16=true) :
    let c := execWords ((convertVectorEntryWords.drop 1)++convertVectorWords) s
    let t := execWords convertBlockWords s
    (∀ j<8, t.mem.read32 (convertBlockOut s i.val+BitVec.ofNat 64 (4*j))=
      disparity32 (BitVec.ofNat 16 (src j).val)) ∧
    (∀ p, 32≤(p-convertBlockOut s i.val).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x141600 ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠15 → t.regs.read r=s.regs.read r) ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 ∨ r=3 → t.readVReg128 r=s.readVReg128 r) ∧
    t.mem=(s.mem.write128 (convertBlockOut s i.val) (c.readVReg128 6)).write128
      (convertBlockOut s i.val+16#64) (c.readVReg128 7) := by
  let a := execWords [0x937f7e0f] s
  let b := execWords [0x3cef6804] a
  let c := execWords convertVectorWords b
  let d := execWords [0x8b30c88f] c
  let t := execWords [0xad001de6] d
  have R := convert_block_cut s a b c d t rfl rfl rfl rfl rfl i src pc index hr values scale bias hw0 hw1
  have E : execWords convertBlockWords s=t := by
    unfold convertBlockWords t d c b a
    rw [show convertVectorEntryWords.drop 1=[0x937f7e0f]++[0x3cef6804] by decide,
      show convertVectorStoreWords=[0x8b30c88f]++[0xad001de6] by decide]
    simp only [execWords,List.foldl_append]
  have F : execWords (convertVectorEntryWords.drop 1++convertVectorWords) s=c := by
    unfold c b a
    rw [show convertVectorEntryWords.drop 1=[0x937f7e0f]++[0x3cef6804] by decide]
    simp only [execWords,List.foldl_append]
  dsimp only
  rw [E,F]
  exact R

#print axioms convert_vector_block

end StereoApprox.Canonical
