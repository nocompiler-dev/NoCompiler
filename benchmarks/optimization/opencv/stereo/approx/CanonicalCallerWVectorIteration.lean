import CanonicalCallerWVectorInterleave
import CanonicalCallerWVectorControl
import CanonicalCallerXVector

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def wVectorOut (s : Arm64.State) := s.regs.read 12-16#64
def wVectorIn (s : Arm64.State) := s.regs.read 11-8#64

theorem w_vector_store_lanes (s : Arm64.State)
    (h0 : s.mem.canWrite (wVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 12) 16=true)
    (i : Nat) (hi : i<4) :
    let t := execWords [0xad3f8d82] s
    t.mem.read32 (wVectorOut s+BitVec.ofNat 64 (4*i))=lane32 (s.readVReg128 2) i ∧
    t.mem.read32 (s.regs.read 12+BitVec.ofNat 64 (4*i))=lane32 (s.readVReg128 3) i := by
  let a := ((s.writeReg64 (.gpr 9) (s.regs.read 12)).writeVReg128 5 (s.readVReg128 2)).writeVReg128 6 (s.readVReg128 3)
  have R := x_vector_store_lanes a h0 h1 i hi
  rw [x_vector_store a h0 h1] at R
  rw [w_vector_store s h0 h1]
  exact R

theorem w_vector_store_other (s : Arm64.State)
    (h0 : s.mem.canWrite (wVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 12) 16=true)
    (p : BitVec 64) (hp : 32≤(p-wVectorOut s).toNat) :
    (execWords [0xad3f8d82] s).mem.read8 p=s.mem.read8 p := by
  let a := ((s.writeReg64 (.gpr 9) (s.regs.read 12)).writeVReg128 5 (s.readVReg128 2)).writeVReg128 6 (s.readVReg128 3)
  have R := x_vector_store_other a h0 h1 p hp
  rw [x_vector_store a h0 h1] at R
  rw [w_vector_store s h0 h1]
  exact R

theorem w_vector_load_frame (s : Arm64.State)
    (h0 : s.mem.canRead (wVectorIn s) 8=true)
    (h1 : s.mem.canRead (s.regs.read 11) 8=true) :
    let t := execWords [0x6d7f8d62] s
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧ t.pc=s.pc+4#64 ∧
    (∀ r : BitVec 5, r≠2 → r≠3 → t.readVReg128 r=s.readVReg128 r) := by
  rw [w_vector_load s h0 h1]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro r h2 h3
  change (if r=3 then _ else if r=2 then _ else s.readVReg128 r)=_
  rw [ite_eq_right h3,ite_eq_right h2]

theorem w_vector_store_frame (s : Arm64.State)
    (h0 : s.mem.canWrite (wVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 12) 16=true) :
    let t := execWords [0xad3f8d82] s
    t.regs=s.regs ∧ t.status=s.status ∧ t.pc=s.pc+4#64 ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) := by
  rw [w_vector_store s h0 h1]
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

#print axioms w_vector_store_lanes
#print axioms w_vector_store_other
#print axioms w_vector_load_frame
#print axioms w_vector_store_frame

def wVectorStep := execWords callerVectorGuardWords

private theorem w_vector_iteration_cut (s a b c t : Arm64.State)
    (ha : a=execWords [0x6d7f8d62] s)
    (hb : b=execWords wArithmeticWords a)
    (hc : c=execWords [0xad3f8d82] b)
    (ht : t=execWords wVectorAdvanceWords c)
    (m : Fin 65536) (src : Nat → Fin 65536)
    (pc : s.pc=0x1028be0)
    (r0 : s.mem.canRead (wVectorIn s) 8=true)
    (r1 : s.mem.canRead (s.regs.read 11) 8=true)
    (values : ∀ j<8, s.mem.read16 (wVectorIn s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val)
    (minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val))
    (offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16)
    (range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16)
    (scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32)
    (placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32)
    (h0 : s.mem.canWrite (wVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 12) 16=true) :
    ExactStep wVectorOut 8 (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t ∧
    t.regs.read 13=s.regs.read 13-8#64 ∧ t.regs.read 11=s.regs.read 11+16#64 ∧
    t.status=s.status ∧
    (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 → t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 13=8 then 0x1028c70 else 0x1028be0) ∧
    t.mem=(s.mem.write128 (wVectorOut s) (b.readVReg128 2)).write128 (s.regs.read 12) (b.readVReg128 3) ∧ t.sp=s.sp := by
  have A : a.mem=s.mem ∧ a.regs=s.regs ∧ a.status=s.status ∧ a.pc=s.pc+4#64 ∧
      (∀ r : BitVec 5, r≠2 → r≠3 → a.readVReg128 r=s.readVReg128 r) := by
    rw [ha]; exact w_vector_load_frame s r0 r1
  have B : b.mem=a.mem ∧ b.regs=a.regs ∧ b.status=a.status ∧
      (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 → b.readVReg128 r=a.readVReg128 r) := by
    rw [hb]; exact w_arithmetic_full_frame a
  have G : b.regs=s.regs := B.2.1.trans A.2.1
  have M : b.mem=s.mem := B.1.trans A.1
  have O : wVectorOut b=wVectorOut s := by unfold wVectorOut; rw [G]
  have H0 : b.mem.canWrite (wVectorOut b) 16=true := by rw [M,O]; exact h0
  have H1 : b.mem.canWrite (b.regs.read 12) 16=true := by rw [M,G]; exact h1
  have C : c.regs=b.regs ∧ c.status=b.status ∧ c.pc=b.pc+4#64 ∧
      (∀ r : BitVec 5, c.readVReg128 r=b.readVReg128 r) := by
    rw [hc]; exact w_vector_store_frame b H0 H1
  have P : c.pc=0x1028c60 := by
    have PB : b.pc=a.pc+BitVec.ofNat 64 (4*wArithmeticWords.length) := by
      rw [hb]; exact w_arithmetic_pc a _ (fun _ h => h)
    rw [C.2.2.1,PB,A.2.2.2.1,pc]; decide
  have T : t.regs.read 13=c.regs.read 13-8#64 ∧
      t.regs.read 12=c.regs.read 12+32#64 ∧ t.regs.read 11=c.regs.read 11+16#64 ∧
      t.mem=c.mem ∧ t.status=c.status ∧
      (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → t.regs.read r=c.regs.read r) ∧
      (∀ r : BitVec 5, t.readVReg128 r=c.readVReg128 r) ∧
      t.pc=(if c.regs.read 13=8 then 0x1028c70 else 0x1028be0) := by
    rw [ht]; exact w_vector_advance c P
  have V (i : Nat) (hi : i<4) :
      lane16 (a.readVReg128 2) i=BitVec.ofNat 16 (src i).val ∧
      lane16 (a.readVReg128 3) i=BitVec.ofNat 16 (src (i+4)).val := by
    rw [ha]
    have L := w_vector_load_lane s r0 r1 i hi
    refine ⟨L.1.trans (values i (by omega)),?_⟩
    have E : s.regs.read 11+BitVec.ofNat 64 (2*i)=wVectorIn s+BitVec.ofNat 64 (2*(i+4)) := by
      unfold wVectorIn; rw [Nat.mul_add,BitVec.ofNat_add]; bv_omega
    change (getSimdLane ((execWords [0x6d7f8d62] s).readVReg128 3) 16 i).truncate 16=_
    rw [L.2,E,values (i+4) (by omega)]
  have Low (i : Nat) (hi : i<4) : lane32 (b.readVReg128 2) i=fastPreW (BitVec.ofNat 16 (src i).val) (BitVec.ofNat 16 m.val) := by
    rw [hb]
    exact w_vector_low_exact a src m (fun j hj => (V j hj).1)
      (fun j hj => by rw [A.2.2.2.2 1 (by decide) (by decide)]; exact minimum j hj)
      (fun j hj => by rw [A.2.2.2.2 11 (by decide) (by decide)]; exact offset j hj)
      (fun j hj => by rw [A.2.2.2.2 12 (by decide) (by decide)]; exact range j hj)
      (fun j hj => by rw [A.2.2.2.2 18 (by decide) (by decide)]; exact scale j hj)
      (fun j hj => by rw [A.2.2.2.2 19 (by decide) (by decide)]; exact placeholder j hj) i hi
  have High (i : Nat) (hi : i<4) : lane32 (b.readVReg128 3) i=fastPreW (BitVec.ofNat 16 (src (i+4)).val) (BitVec.ofNat 16 m.val) := by
    rw [hb]
    exact w_vector_high_exact a (fun j => src (j+4)) m (fun j hj => (V j hj).2)
      (fun j hj => by rw [A.2.2.2.2 1 (by decide) (by decide)]; exact minimum j hj)
      (fun j hj => by rw [A.2.2.2.2 11 (by decide) (by decide)]; exact offset j hj)
      (fun j hj => by rw [A.2.2.2.2 12 (by decide) (by decide)]; exact range j hj)
      (fun j hj => by rw [A.2.2.2.2 18 (by decide) (by decide)]; exact scale j hj)
      (fun j hj => by rw [A.2.2.2.2 19 (by decide) (by decide)]; exact placeholder j hj) i hi
  refine ⟨⟨?_,?_,?_⟩,?_,?_,T.2.2.2.2.1.trans (C.2.1.trans (B.2.2.1.trans A.2.2.1)),?_,?_,?_,?_,?_⟩
  · unfold wVectorOut; rw [T.2.1,C.1,G]; bv_omega
  · intro p hp
    rw [T.2.2.2.1,hc]
    exact (w_vector_store_other b H0 H1 p (by rw [O]; exact hp)).trans (congrArg (fun mem => mem.read8 p) M)
  · intro j hj
    rw [T.2.2.2.1,hc]
    by_cases h : j<4
    · rw [← O]
      exact (w_vector_store_lanes b H0 H1 j h).1.trans (Low j h)
    · have h4 : j-4<4 := by omega
      have E : wVectorOut s+BitVec.ofNat 64 (4*j)=b.regs.read 12+BitVec.ofNat 64 (4*(j-4)) := by
        unfold wVectorOut; rw [G,show 4*j=16+4*(j-4) by omega,BitVec.ofNat_add]; bv_omega
      rw [E,(w_vector_store_lanes b H0 H1 (j-4) h4).2,High (j-4) h4,show j-4+4=j by omega]
  · rw [T.1,C.1,G]
  · rw [T.2.2.1,C.1,G]
  · intro r h13 h12 h11
    rw [T.2.2.2.2.2.1 r h13 h12 h11,C.1,G]
  · intro r hr
    rw [T.2.2.2.2.2.2.1 r,C.2.2.2 r,B.2.2.2 r hr]
    apply A.2.2.2.2 <;> rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [T.2.2.2.2.2.2.2,C.1,G]
  · rw [T.2.2.2.1,hc,w_vector_store b H0 H1]
    change (b.mem.write128 (wVectorOut b) (b.readVReg128 2)).write128 (b.regs.read 12) (b.readVReg128 3)=_
    rw [M,O,G]
  · have AS : a.sp=s.sp := by rw [ha,w_vector_load s r0 r1]; rfl
    have BS : b.sp=a.sp := by rw [hb]; exact w_arithmetic_sp a _ (fun _ h => h)
    have CS : c.sp=b.sp := by rw [hc,w_vector_store b H0 H1]; rfl
    have TS : t.sp=c.sp := by
      rw [ht]; exact w_vector_advance_sp c
    exact TS.trans (CS.trans (BS.trans AS))

#print axioms w_vector_iteration_cut

theorem w_vector_iteration (s : Arm64.State)
    (m : Fin 65536) (src : Nat → Fin 65536)
    (pc : s.pc=0x1028be0)
    (r0 : s.mem.canRead (wVectorIn s) 8=true)
    (r1 : s.mem.canRead (s.regs.read 11) 8=true)
    (values : ∀ j<8, s.mem.read16 (wVectorIn s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val)
    (minimum : ∀ j<2, lane64 (s.readVReg128 1) j=signedDisparity64 (BitVec.ofNat 16 m.val))
    (offset : ∀ j<4, lane16 (s.readVReg128 11) j=0xfff0#16)
    (range : ∀ j<4, lane16 (s.readVReg128 12) j=4081#16)
    (scale : ∀ j<4, lane32 (s.readVReg128 18) j=0x3f200000#32)
    (placeholder : ∀ j<4, lane32 (s.readVReg128 19) j=0x41200000#32)
    (h0 : s.mem.canWrite (wVectorOut s) 16=true)
    (h1 : s.mem.canWrite (s.regs.read 12) 16=true) :
    let b := execWords (callerVectorGuardWords.take 31) s
    let t := wVectorStep s
    ExactStep wVectorOut 8 (fun j => fastPreW (BitVec.ofNat 16 (src j).val) (BitVec.ofNat 16 m.val)) s t ∧
    t.regs.read 13=s.regs.read 13-8#64 ∧ t.regs.read 11=s.regs.read 11+16#64 ∧
    t.status=s.status ∧
    (∀ r : BitVec 5, r≠13 → r≠12 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=1 ∨ r=11 ∨ r=12 ∨ r=18 ∨ r=19 ∨ r=0 ∨ r=9 ∨ r=10 → t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 13=8 then 0x1028c70 else 0x1028be0) ∧
    t.mem=(s.mem.write128 (wVectorOut s) (b.readVReg128 2)).write128 (s.regs.read 12) (b.readVReg128 3) ∧ t.sp=s.sp := by
  let a := execWords [0x6d7f8d62] s
  let b := execWords wArithmeticWords a
  let c := execWords [0xad3f8d82] b
  let t := execWords wVectorAdvanceWords c
  have R := w_vector_iteration_cut s a b c t rfl rfl rfl rfl m src pc r0 r1 values minimum offset range scale placeholder h0 h1
  have E : wVectorStep s=t := by
    unfold wVectorStep t c b a
    conv => lhs; rw [show callerVectorGuardWords=[0x6d7f8d62]++wArithmeticWords++[0xad3f8d82]++wVectorAdvanceWords by decide]
    simp only [execWords,List.foldl_append]
  have F : execWords (callerVectorGuardWords.take 31) s=b := by
    unfold b a
    rw [show callerVectorGuardWords.take 31=[0x6d7f8d62]++wArithmeticWords by decide]
    simp only [execWords,List.foldl_append]
  dsimp only
  rw [E,F]
  exact R

#print axioms w_vector_iteration

end StereoApprox.Canonical
