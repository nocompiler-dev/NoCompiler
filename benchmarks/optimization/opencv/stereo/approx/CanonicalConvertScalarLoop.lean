import CanonicalConvert
import CanonicalCallerWLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def convertIn (s : Arm64.State) := s.regs.read 0+(s.regs.read 18 <<< 1)
def convertOut (s : Arm64.State) := s.regs.read 4+(s.regs.read 18 <<< 2)

theorem convert_scalar_load (s : Arm64.State) (h : s.mem.canRead (convertIn s) 2=true) :
    execWords [0x78f2780f] s =
      (s.writeReg .W32 (.gpr 15) (s.mem.readSized .H16 true (convertIn s))).advancePC := by
  change (if !(s.mem.canRead (convertIn s) 2) then _ else _) = _
  rw [h]
  rfl

theorem convert_scalar_store (s : Arm64.State) (h : s.mem.canWrite (convertOut s) 4=true) :
    execWords [0xbc327884] s=(s.setMem (s.mem.write32 (convertOut s) (s.readVReg32 4))).advancePC := by
  change (if !(s.mem.canWrite (convertOut s) 4) then _ else _) = _
  rw [h]
  rfl

theorem convert_scalar_advance (s : Arm64.State) (hp : s.pc=0x141734) :
    let t := execWords (convertScalarLoopWords.drop 4) s
    t.regs.read 18=s.regs.read 18+1#64 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠18 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg128 r=s.readVReg128 r) ∧
    t.pc=(if s.regs.read 11=s.regs.read 18+1#64 then 0x141740 else 0x141724) := by
  let a := (s.writeReg64 (.gpr 18) (s.regs.read 18+1#64)).advancePC
  have A : execWords [0x91000652] s=a := by
    change (s.writeReg64 (.gpr 18) (AddWithCarry64 (s.regs.read 18) 1#64 false).1).advancePC=_
    have H (v : BitVec 64) : (AddWithCarry64 v 1#64 false).1=v+1#64 := by
      change ((0#65+((1#64).zeroExtend 65+v.zeroExtend 65)).truncate 64)=_
      bv_decide
    rw [H]
  let b := (a.setPState (AddWithCarry64 (a.regs.read 11) (~~~a.regs.read 18) true).2).advancePC
  have B : execWords [0xeb12017f] a=b := by
    change (a.setPState (AddWithCarry64 (a.regs.read 11) (~~~(a.regs.read 18 <<< 0)) true).2).advancePC=_
    rw [BitVec.shiftLeft_zero]
  have C : execWords [0x54ffff41] b=if !b.pstate.z then b.setPC (b.pc+(-24#64)) else b.advancePC := rfl
  have Z : b.pstate.z=(s.regs.read 11 == s.regs.read 18+1#64) := cmp64_zero _ _
  dsimp only
  rw [show convertScalarLoopWords.drop 4=[0x91000652,0xeb12017f,0x54ffff41] by decide,exec_cons,A,exec_cons,B,C,Z]
  by_cases h : s.regs.read 11=s.regs.read 18+1#64
  · rw [show (s.regs.read 11 == s.regs.read 18+1#64)=true from beq_iff_eq.mpr h,ite_eq_left h]
    refine ⟨rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r hr; change (if r=18 then _ else s.regs.read r)=_; rw [ite_eq_right hr]
    · change s.pc+4#64+4#64+4#64=_
      rw [hp]; decide
  · rw [show (s.regs.read 11 == s.regs.read 18+1#64)=false from Bool.eq_false_iff.mpr (fun e => h (beq_iff_eq.mp e)),ite_eq_right h]
    refine ⟨rfl,rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro r hr; change (if r=18 then _ else s.regs.read r)=_; rw [ite_eq_right hr]
    · change s.pc+4#64+4#64+(-24#64)=_
      rw [hp]; decide

#print axioms convert_scalar_load
#print axioms convert_scalar_store
#print axioms convert_scalar_advance

def convertScalarStep := execWords convertScalarLoopWords

private theorem convert_offset_next (a b : BitVec 64) : a+((b+1#64)<<<2)=a+(b<<<2)+4#64 := by bv_decide

private theorem convert_scalar_iteration_cut (s a b c t : Arm64.State)
    (ha : a=execWords [0x78f2780f] s) (hb : b=execWords convertScalarWords a)
    (hc : c=execWords [0xbc327884] b) (ht : t=execWords (convertScalarLoopWords.drop 4) c)
    (d : Fin 65536) (pc : s.pc=0x141724)
    (hr : s.mem.canRead (convertIn s) 2=true)
    (hd : s.mem.read16 (convertIn s)=BitVec.ofNat 16 d.val)
    (hw : s.mem.canWrite (convertOut s) 4=true)
    (scale : s.readVReg32 0=0x3d800000) (bias : s.readVReg32 1=0) :
    ExactStep convertOut 1 (fun _ => disparity32 (BitVec.ofNat 16 d.val)) s t ∧
    t.mem=s.mem.write32 (convertOut s) (disparity32 (BitVec.ofNat 16 d.val)) ∧
    t.regs.read 18=s.regs.read 18+1#64 ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠15 → r≠18 → t.regs.read r=s.regs.read r) ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.readVReg32 1=s.readVReg32 1 ∧
    t.pc=(if s.regs.read 11=s.regs.read 18+1#64 then 0x141740 else 0x141724) := by
  have A : a=(s.writeReg .W32 (.gpr 15) (s.mem.readSized .H16 true (convertIn s))).advancePC := by
    rw [ha]; exact convert_scalar_load s hr
  have X : (a.regs.read 15).truncate 32=(BitVec.ofNat 16 d.val).signExtend 32 := by
    rw [A]
    change (((s.mem.read16 (convertIn s)).signExtend 64).truncate 32 |>.zeroExtend 64).truncate 32=_
    rw [hd]
    have H (v : BitVec 16) : ((v.signExtend 64).truncate 32 |>.zeroExtend 64).truncate 32=v.signExtend 32 := by bv_decide
    exact H _
  have B : b.readVReg32 4=disparity32 (BitVec.ofNat 16 d.val) ∧ b.mem=a.mem := by
    rw [hb]; exact convert_scalar_arithmetic a d X (by rw [A]; exact scale) (by rw [A]; exact bias)
  have BF : b.regs=a.regs ∧ b.status=a.status ∧ b.pc=a.pc+8#64 ∧
      b.readVReg32 0=a.readVReg32 0 ∧ b.readVReg32 1=a.readVReg32 1 := by
    rw [hb]; refine ⟨rfl,rfl,?_,rfl,rfl⟩
    change a.pc+4#64+4#64=_
    bv_omega
  have O : convertOut b=convertOut s := by unfold convertOut; rw [BF.1,A]; rfl
  have M : b.mem=s.mem := by rw [B.2,A]; rfl
  have C : c=(b.setMem (b.mem.write32 (convertOut b) (b.readVReg32 4))).advancePC := by
    rw [hc]; exact convert_scalar_store b (by rw [M,O]; exact hw)
  have P : c.pc=0x141734 := by rw [C]; change b.pc+4#64=_; rw [BF.2.2.1,A]; change s.pc+4#64+8#64+4#64=_; rw [pc]; decide
  have T : t.regs.read 18=c.regs.read 18+1#64 ∧ t.mem=c.mem ∧ t.status=c.status ∧
      (∀ r : BitVec 5, r≠18 → t.regs.read r=c.regs.read r) ∧
      (∀ r : BitVec 5, t.readVReg128 r=c.readVReg128 r) ∧
      t.pc=(if c.regs.read 11=c.regs.read 18+1#64 then 0x141740 else 0x141724) := by
    rw [ht]; exact convert_scalar_advance c P
  have G (r : BitVec 5) (hr : r≠15) : c.regs.read r=s.regs.read r := by
    rw [C]; change b.regs.read r=_
    rw [BF.1,A]
    change (if r=15 then _ else s.regs.read r)=_
    rw [ite_eq_right hr]
  have Mem : t.mem=s.mem.write32 (convertOut s) (disparity32 (BitVec.ofNat 16 d.val)) := by
    rw [T.2.1,C]; change b.mem.write32 (convertOut b) (b.readVReg32 4)=_
    rw [M,O,B.1]
  have Next : t.regs.read 18=s.regs.read 18+1#64 := by rw [T.1,G 18 (by decide)]
  have Frame (r : BitVec 5) (h15 : r≠15) (h18 : r≠18) :
      t.regs.read r=s.regs.read r := (T.2.2.2.1 r h18).trans (G r h15)
  refine ⟨⟨?_,?_,?_⟩,Mem,Next,?_,Frame,?_,?_,?_⟩
  · unfold convertOut
    rw [Frame 4 (by decide) (by decide),Next]
    exact convert_offset_next _ _
  · intro p hp; rw [Mem]; exact w_other_byte _ _ _ _ hp
  · intro j hj
    have J : j=0 := by omega
    subst j
    rw [Mem]
    simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    exact w_read_after_write _ _ _
  · rw [T.2.2.1,C]; change b.status=_
    rw [BF.2.1,A]; rfl
  · change (t.readVReg128 0).truncate 32=_
    rw [T.2.2.2.2.1 0,C]; change b.readVReg32 0=_
    rw [BF.2.2.2.1,A]; rfl
  · change (t.readVReg128 1).truncate 32=_
    rw [T.2.2.2.2.1 1,C]; change b.readVReg32 1=_
    rw [BF.2.2.2.2,A]; rfl
  · rw [T.2.2.2.2.2,G 11 (by decide),G 18 (by decide)]

#print axioms convert_scalar_iteration_cut

theorem convert_scalar_iteration (s : Arm64.State)
    (d : Fin 65536) (pc : s.pc=0x141724)
    (hr : s.mem.canRead (convertIn s) 2=true)
    (hd : s.mem.read16 (convertIn s)=BitVec.ofNat 16 d.val)
    (hw : s.mem.canWrite (convertOut s) 4=true)
    (scale : s.readVReg32 0=0x3d800000) (bias : s.readVReg32 1=0) :
    let t := convertScalarStep s
    ExactStep convertOut 1 (fun _ => disparity32 (BitVec.ofNat 16 d.val)) s t ∧
    t.mem=s.mem.write32 (convertOut s) (disparity32 (BitVec.ofNat 16 d.val)) ∧
    t.regs.read 18=s.regs.read 18+1#64 ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠15 → r≠18 → t.regs.read r=s.regs.read r) ∧
    t.readVReg32 0=s.readVReg32 0 ∧ t.readVReg32 1=s.readVReg32 1 ∧
    t.pc=(if s.regs.read 11=s.regs.read 18+1#64 then 0x141740 else 0x141724) := by
  let a := execWords [0x78f2780f] s
  let b := execWords convertScalarWords a
  let c := execWords [0xbc327884] b
  let t := execWords (convertScalarLoopWords.drop 4) c
  have R := convert_scalar_iteration_cut s a b c t rfl rfl rfl rfl d pc hr hd hw scale bias
  have E : convertScalarStep s=t := by
    unfold convertScalarStep t c b a
    conv => lhs; rw [show convertScalarLoopWords=[0x78f2780f]++convertScalarWords++[0xbc327884]++convertScalarLoopWords.drop 4 by decide]
    simp only [execWords,List.foldl_append]
  dsimp only
  rw [E]
  exact R

#print axioms convert_scalar_iteration

structure ConvertScalarHead (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x141724
  index : s.regs.read 18=BitVec.ofNat 64 start
  endReg : s.regs.read 11=BitVec.ofNat 64 (start+n)
  bound : start+n≤2592
  scale : s.readVReg32 0=0x3d800000
  bias : s.readVReg32 1=0
  reads : ∀ j<n, s.mem.canRead (convertIn s+BitVec.ofNat 64 (2*j)) 2=true
  values : ∀ j<n, s.mem.read16 (convertIn s+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src j).val
  writes : ∀ j<n, s.mem.canWrite (convertOut s+BitVec.ofNat 64 (4*j)) 4=true
  separate : ∀ j<n, ∀ k<n, ∀ i<2,
    4≤(convertIn s+BitVec.ofNat 64 (2*j)+BitVec.ofNat 64 i-
      (convertOut s+BitVec.ofNat 64 (4*k))).toNat

private theorem convert_in_next (a b : BitVec 64) : a+((b+1#64)<<<1)=a+(b<<<1)+2#64 := by bv_decide

theorem convert_scalar_loop_step (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : ConvertScalarHead src start (n+1) s) :
    let t := convertScalarStep s
    ExactStep convertOut 1 (fun j => disparity32 (BitVec.ofNat 16 (src j).val)) s t ∧
    t.status=s.status ∧ t.pc=(if n=0 then 0x141740 else 0x141724) ∧
    t.regs.read 18=BitVec.ofNat 64 (start+1) ∧
    (0<n → ConvertScalarHead (fun j => src (j+1)) (start+1) n t) := by
  have R := h.reads 0 (by omega)
  have V := h.values 0 (by omega)
  have W := h.writes 0 (by omega)
  simp only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at R V W
  have I := convert_scalar_iteration s (src 0) h.pc R V W h.scale h.bias
  let t := convertScalarStep s
  have C : t.regs.read 18=BitVec.ofNat 64 (start+1) := by rw [I.2.2.1,h.index,BitVec.ofNat_add]
  have P : t.pc=(if n=0 then 0x141740 else 0x141724) := by
    rw [I.2.2.2.2.2.2.2,h.endReg,h.index,← BitVec.ofNat_add]
    have J : BitVec.ofNat 64 (start+(n+1))=BitVec.ofNat 64 (start+1) ↔ n=0 := by
      constructor
      · intro e
        have H := congrArg BitVec.toNat e
        have := h.bound
        simp [Nat.mod_eq_of_lt (show start+(n+1)<2^64 by omega),Nat.mod_eq_of_lt (show start+1<2^64 by omega)] at H
        omega
      · intro e; rw [e]
    by_cases z : n=0
    · rw [ite_eq_left (J.mpr z),ite_eq_left z]
    · rw [ite_eq_right (fun he => z (J.mp he)),ite_eq_right z]
  have F : ExactStep convertOut 1 (fun j => disparity32 (BitVec.ofNat 16 (src j).val)) s t := by
    refine ⟨I.1.next,I.1.other,?_⟩
    intro j hj
    have J : j=0 := by omega
    subst j
    exact I.1.outputs 0 (by decide)
  have A : convertIn t=convertIn s+2#64 := by
    unfold convertIn
    rw [I.2.2.2.2.1 0 (by decide) (by decide),I.2.2.1]
    exact convert_in_next _ _
  have SA (j : Nat) : convertIn t+BitVec.ofNat 64 (2*j)=convertIn s+BitVec.ofNat 64 (2*(j+1)) := by
    rw [A,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
  have SB (j : Nat) : convertOut t+BitVec.ofNat 64 (4*j)=convertOut s+BitVec.ofNat 64 (4*(j+1)) := by
    rw [F.next,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
  refine ⟨F,I.2.2.2.1,P,C,?_⟩
  intro hn
  refine ⟨by rw [P,ite_eq_right (by omega)],C,?_,by have := h.bound; omega,?_,?_,?_,?_,?_,?_⟩
  · rw [I.2.2.2.2.1 11 (by decide) (by decide),h.endReg,show start+1+n=start+(n+1) by omega]
  · exact I.2.2.2.2.2.1.trans h.scale
  · exact I.2.2.2.2.2.2.1.trans h.bias
  · intro j hj
    rw [SA,I.2.1]
    exact w_read_permission _ _ _ _ (h.reads (j+1) (by omega))
  · intro j hj
    rw [SA,I.2.1]
    have E : (s.mem.write32 (convertOut s) (disparity32 (BitVec.ofNat 16 (src 0).val))).read16
        (convertIn s+BitVec.ofNat 64 (2*(j+1)))=s.mem.read16 (convertIn s+BitVec.ofNat 64 (2*(j+1))) := by
      unfold Memory.read16
      rw [w_other_byte _ _ _ _ (by simpa using h.separate (j+1) (by omega) 0 (by omega) 0 (by decide)),
        w_other_byte _ _ _ _ (by simpa using h.separate (j+1) (by omega) 0 (by omega) 1 (by decide))]
    rw [E,h.values (j+1) (by omega)]
  · intro j hj
    rw [SB,I.2.1]
    have H (mem : Memory) (a p : BitVec 64) (v : BitVec 32) :
        (mem.write32 a v).canWrite p 4=mem.canWrite p 4 := by
      simpa only [Memory.writeSized,show (v.zeroExtend 64).truncate 32=v by simp] using
        NoCompiler.ISA.AArch64.Lowering.canWrite_after_store mem .W32 a (v.zeroExtend 64) p 4
    rw [H]
    exact h.writes (j+1) (by omega)
  · intro j hj k hk i hi
    rw [SA,SB]
    exact h.separate (j+1) (by omega) (k+1) (by omega) i hi

#print axioms convert_scalar_loop_step

theorem convert_scalar_loop_trace (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : ConvertScalarHead src start (n+1) s) :
    ExactTrace convertScalarStep convertOut 1 (n+1) (fun j => disparity32 (BitVec.ofNat 16 (src j).val)) s ∧
    (runN convertScalarStep (n+1) s).pc=0x141740 ∧
    (runN convertScalarStep (n+1) s).status=s.status := by
  induction n generalizing s src start with
  | zero =>
    have H := convert_scalar_loop_step src start 0 s h
    exact ⟨⟨H.1,trivial⟩,H.2.2.1,H.2.1⟩
  | succ n ih =>
    have H := convert_scalar_loop_step src start (n+1) s h
    have R := ih (fun j => src (j+1)) (start+1) (convertScalarStep s) (H.2.2.2.2 (by omega))
    exact ⟨⟨H.1,R.1⟩,R.2.1,R.2.2.trans H.2.1⟩

theorem convert_scalar_loop_exact (src : Nat → Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : ConvertScalarHead src start (n+1) s) :
    ExactPhase convertOut 1 (n+1) (fun j => disparity32 (BitVec.ofNat 16 (src j).val)) s
      (runN convertScalarStep (n+1) s) ∧
    (runN convertScalarStep (n+1) s).pc=0x141740 ∧
    (runN convertScalarStep (n+1) s).status=s.status := by
  have T := convert_scalar_loop_trace src start n s h
  have B : 4*1*(n+1)<2^64 := by have := h.bound; omega
  exact ⟨exact_phase convertScalarStep convertOut 1 (n+1) _ s B T.1,T.2⟩

#print axioms convert_scalar_loop_exact

end StereoApprox.Canonical
