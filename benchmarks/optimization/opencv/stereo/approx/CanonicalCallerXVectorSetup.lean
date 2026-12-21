import CanonicalCallerXVectorLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem x_setup_mask (s : Arm64.State) :
    (execWords [0x927d6e88] s).regs.read 8 = s.regs.read 20 &&& 0x7ffffff8#64 := rfl

theorem x_setup_count_exact : ∀ w : Fin 2593,
    BitVec.ofNat 64 w.val &&& 0x7ffffff8#64 = BitVec.ofNat 64 (8*(w.val/8)) := by native_decide

theorem x_setup_adrp (s : Arm64.State) (hp : s.pc=0x1028a3c) :
    (execWords [0xd0fffec9] s).regs.read 9=0x1002000 := by
  change (s.pc &&& 0xfffffffffffff000#64)+(-0x26000#64)=_
  rw [hp]; decide

theorem x_setup_constant (s : Arm64.State)
    (h9 : s.regs.read 9=0x1002000)
    (hr : s.mem.canRead 0x1002530 16=true)
    (hv : s.mem.read128 0x1002530=0x00000003000000020000000100000000#128) :
    execWords [0x3dc14d22] s=(s.writeVReg128 2 0x00000003000000020000000100000000#128).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 9+1328#64) 16) then _ else _) = _
  have H : s.mem.canRead (s.regs.read 9+1328#64) 16=true := by
    rw [h9]; exact hr
  rw [H]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false]
  change (s.writeVReg128 2 (s.mem.read128 (s.regs.read 9+1328#64))).advancePC=_
  rw [h9]
  change (s.writeVReg128 2 (s.mem.read128 0x1002530)).advancePC=_
  rw [hv]

theorem x_setup_constants (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4f000483] s).readVReg128 3) i=4#32 ∧
    lane32 ((execWords [0x4f000504] s).readVReg128 4) i=8#32 := by
  have J : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  change lane32 0x00000004000000040000000400000004#128 i=4#32 ∧
    lane32 0x00000008000000080000000800000008#128 i=8#32
  rcases J with rfl|rfl|rfl|rfl <;> decide

#print axioms x_setup_mask
#print axioms x_setup_count_exact
#print axioms x_setup_adrp
#print axioms x_setup_constant
#print axioms x_setup_constants

theorem x_setup_center (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4e040401] s).readVReg128 1) i=s.readVReg32 0 := by
  change lane32 (mapSimdLanes true 32 0#128 (fun _ => getSimdLane (s.readVReg128 0) 32 0)) i=_
  unfold lane32
  rw [getSimdLane_trunc32,laneN_map (by decide),ite_eq_left (show i<(if true then 128 else 64)/32 from hi)]
  have H (v : BitVec 128) : (BitVec.ofNat 64 ((getSimdLane v 32 0).toNat % 2^32)).truncate 32=v.truncate 32 := by
    have E : getSimdLane v 32 0=(v.truncate 32).zeroExtend 128 := by
      unfold getSimdLane
      bv_decide
    rw [E]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  exact H _

#print axioms x_setup_center

private theorem x_setup_prefix_cut (s a b t : Arm64.State)
    (ha : a=execWords [0x927d6e88] s) (hb : b=execWords [0x4e040401] a)
    (ht : t=execWords [0xd0fffec9] b)
    (width : Fin 2593) (hp : s.pc=0x1028a34)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val) :
    t.pc=0x1028a40 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    t.regs.read 9=0x1002000 ∧ t.regs.read 8=BitVec.ofNat 64 (8*(width.val/8)) ∧
    t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧
    t.readVReg32 0=s.readVReg32 0 ∧
    (∀ i<4, lane32 (t.readVReg128 1) i=center32 width.val) := by
  have A : a.pc=s.pc+4#64 ∧ a.mem=s.mem ∧ a.status=s.status ∧
      a.regs.read 8=s.regs.read 20 &&& 0x7ffffff8#64 ∧ a.regs.read 19=s.regs.read 19 ∧
      a.regs.read 20=s.regs.read 20 ∧ a.readVReg32 0=s.readVReg32 0 := by
    rw [ha]; exact ⟨rfl,rfl,rfl,x_setup_mask s,rfl,rfl,rfl⟩
  have B : b.pc=a.pc+4#64 ∧ b.mem=a.mem ∧ b.status=a.status ∧ b.regs=a.regs ∧
      b.readVReg32 0=a.readVReg32 0 ∧ (∀ i<4, lane32 (b.readVReg128 1) i=a.readVReg32 0) := by
    rw [hb]; exact ⟨rfl,rfl,rfl,rfl,rfl,x_setup_center a⟩
  have P : b.pc=0x1028a3c := by rw [B.1,A.1,hp]; decide
  have C : t.pc=b.pc+4#64 ∧ t.mem=b.mem ∧ t.status=b.status ∧
      t.regs.read 9=0x1002000 ∧ t.regs.read 8=b.regs.read 8 ∧ t.regs.read 19=b.regs.read 19 ∧
      t.regs.read 20=b.regs.read 20 ∧ t.readVReg32 0=b.readVReg32 0 ∧
      t.readVReg128 1=b.readVReg128 1 := by
    rw [ht]; exact ⟨rfl,rfl,rfl,x_setup_adrp b P,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,C.2.1.trans (B.2.1.trans A.2.1),C.2.2.1.trans (B.2.2.1.trans A.2.2.1),
    C.2.2.2.1,?_,?_,?_,?_,?_⟩
  · rw [C.1,P]; decide
  · rw [C.2.2.2.2.1,B.2.2.2.1,A.2.2.2.1,hw]
    exact x_setup_count_exact width
  · rw [C.2.2.2.2.2.1,B.2.2.2.1,A.2.2.2.2.1]
  · rw [C.2.2.2.2.2.2.1,B.2.2.2.1,A.2.2.2.2.2.1]
  · rw [C.2.2.2.2.2.2.2.1,B.2.2.2.2.1,A.2.2.2.2.2.2]
  · intro i hi
    rw [C.2.2.2.2.2.2.2.2,B.2.2.2.2.2 i hi,A.2.2.2.2.2.2,hc]

theorem x_setup_prefix (s : Arm64.State) (width : Fin 2593)
    (hp : s.pc=0x1028a34)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val) :
    let t := execWords (callerXVectorSetupWords.take 3) s
    t.pc=0x1028a40 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    t.regs.read 9=0x1002000 ∧ t.regs.read 8=BitVec.ofNat 64 (8*(width.val/8)) ∧
    t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧
    t.readVReg32 0=s.readVReg32 0 ∧
    (∀ i<4, lane32 (t.readVReg128 1) i=center32 width.val) := by
  let a := execWords [0x927d6e88] s
  let b := execWords [0x4e040401] a
  let t := execWords [0xd0fffec9] b
  have R := x_setup_prefix_cut s a b t rfl rfl rfl width hp hw hc
  dsimp only
  rw [show callerXVectorSetupWords.take 3=[0x927d6e88,0x4e040401,0xd0fffec9] by decide]
  simp only [exec_cons]
  exact R

private theorem x_setup_pointer (s : Arm64.State) :
    execWords [0x91004269] s=(s.writeReg64 (.gpr 9) (s.regs.read 19+16#64)).advancePC := by
  change (s.writeReg64 (.gpr 9) (AddWithCarry64 (s.regs.read 19) 16#64 false).1).advancePC=_
  have H (a : BitVec 64) : (AddWithCarry64 a 16#64 false).1=a+16#64 := by
    change ((0#65+((16#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [H]

theorem x_setup_suffix (s : Arm64.State) (hp : s.pc=0x1028a44) :
    let t := execWords (callerXVectorSetupWords.drop 4) s
    t.pc=0x1028a60 ∧ t.mem=s.mem ∧ t.status=s.status ∧
    xVectorOut t=s.regs.read 19 ∧ t.regs.read 10=s.regs.read 8 ∧
    t.regs.read 8=s.regs.read 8 ∧ t.regs.read 19=s.regs.read 19 ∧
    t.regs.read 20=s.regs.read 20 ∧
    t.readVReg128 0=s.readVReg128 0 ∧ t.readVReg128 1=s.readVReg128 1 ∧
    t.readVReg128 2=s.readVReg128 2 ∧
    (∀ i<4, lane32 (t.readVReg128 3) i=4#32 ∧ lane32 (t.readVReg128 4) i=8#32) := by
  dsimp only
  rw [show callerXVectorSetupWords.drop 4=[0x91004269,0x4f000483,0x4f000504,0xaa0803ea,0xd503201f,0xd503201f,0xd503201f] by decide,exec_cons,x_setup_pointer]
  refine ⟨?_,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    rw [hp]; decide
  · change s.regs.read 19+16#64-16#64=_
    bv_omega
  · change (0#64 ||| shiftVal .W64 (s.regs.read 8) .LSL 0)=_
    simp [shiftVal,shift64]
  · intro i hi
    exact x_setup_constants s i hi

#print axioms x_setup_prefix
#print axioms x_setup_suffix

private theorem x_setup_entry_cut (s a b t : Arm64.State)
    (ha : a=execWords (callerXVectorSetupWords.take 3) s)
    (hb : b=execWords [0x3dc14d22] a)
    (ht : t=execWords (callerXVectorSetupWords.drop 4) b)
    (width : Fin 2593) (hp : s.pc=0x1028a34)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hr : s.mem.canRead 0x1002530 16=true)
    (hv : s.mem.read128 0x1002530=0x00000003000000020000000100000000#128)
    (writes : ∀ j<2*(width.val/8), s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (16*j)) 16=true) :
    XVectorHead width.val 0 (width.val/8) t ∧ xVectorOut t=s.regs.read 19 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.regs.read 8=BitVec.ofNat 64 (8*(width.val/8)) ∧
    t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧ t.readVReg32 0=s.readVReg32 0 := by
  have A : a.pc=0x1028a40 ∧ a.mem=s.mem ∧ a.status=s.status ∧
      a.regs.read 9=0x1002000 ∧ a.regs.read 8=BitVec.ofNat 64 (8*(width.val/8)) ∧
      a.regs.read 19=s.regs.read 19 ∧ a.regs.read 20=s.regs.read 20 ∧
      a.readVReg32 0=s.readVReg32 0 ∧
      (∀ i<4, lane32 (a.readVReg128 1) i=center32 width.val) := by
    rw [ha]; exact x_setup_prefix s width hp hw hc
  have B : b=(a.writeVReg128 2 0x00000003000000020000000100000000#128).advancePC := by
    rw [hb]
    exact x_setup_constant a A.2.2.2.1 (by rw [A.2.1]; exact hr) (by rw [A.2.1]; exact hv)
  have P : b.pc=0x1028a44 := by rw [B]; change a.pc+4#64=_; rw [A.1]; decide
  have M : b.mem=s.mem := by rw [B]; exact A.2.1
  have G : b.regs=a.regs := by rw [B]; rfl
  have S : b.status=s.status := by rw [B]; exact A.2.2.1
  have C : t.pc=0x1028a60 ∧ t.mem=b.mem ∧ t.status=b.status ∧
      xVectorOut t=b.regs.read 19 ∧ t.regs.read 10=b.regs.read 8 ∧
      t.regs.read 8=b.regs.read 8 ∧ t.regs.read 19=b.regs.read 19 ∧
      t.regs.read 20=b.regs.read 20 ∧
      t.readVReg128 0=b.readVReg128 0 ∧ t.readVReg128 1=b.readVReg128 1 ∧
      t.readVReg128 2=b.readVReg128 2 ∧
      (∀ i<4, lane32 (t.readVReg128 3) i=4#32 ∧ lane32 (t.readVReg128 4) i=8#32) := by
    rw [ht]; exact x_setup_suffix b P
  have O : xVectorOut t=s.regs.read 19 := by rw [C.2.2.2.1,G,A.2.2.2.2.2.1]
  have N : t.mem=s.mem := C.2.1.trans M
  refine ⟨⟨C.1,?_,?_,by have := width.isLt; omega,?_,?_,?_,?_,?_⟩,O,N,C.2.2.1.trans S,?_,?_,?_,?_⟩
  · rw [C.2.2.2.2.1,G,A.2.2.2.2.1]
  · omega
  · intro i hi
    rw [C.2.2.2.2.2.2.2.2.2.2.1,B]
    change lane32 0x00000003000000020000000100000000#128 i=_
    have J : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases J with rfl|rfl|rfl|rfl <;> decide
  · intro i hi; exact (C.2.2.2.2.2.2.2.2.2.2.2 i hi).1
  · intro i hi; exact (C.2.2.2.2.2.2.2.2.2.2.2 i hi).2
  · intro i hi
    rw [C.2.2.2.2.2.2.2.2.2.1,B]
    exact A.2.2.2.2.2.2.2.2 i hi
  · intro j hj; rw [N,O]; exact writes j hj
  · rw [C.2.2.2.2.2.1,G,A.2.2.2.2.1]
  · rw [C.2.2.2.2.2.2.1,G,A.2.2.2.2.2.1]
  · rw [C.2.2.2.2.2.2.2.1,G,A.2.2.2.2.2.2.1]
  · change (t.readVReg128 0).truncate 32=_
    rw [C.2.2.2.2.2.2.2.2.1,B]
    exact A.2.2.2.2.2.2.2.1

#print axioms x_setup_entry_cut

theorem x_vector_setup (s : Arm64.State)
    (width : Fin 2593) (hp : s.pc=0x1028a34)
    (hw : s.regs.read 20=BitVec.ofNat 64 width.val)
    (hc : s.readVReg32 0=center32 width.val)
    (hr : s.mem.canRead 0x1002530 16=true)
    (hv : s.mem.read128 0x1002530=0x00000003000000020000000100000000#128)
    (writes : ∀ j<2*(width.val/8), s.mem.canWrite (s.regs.read 19+BitVec.ofNat 64 (16*j)) 16=true) :
    let t := execWords callerXVectorSetupWords s
    XVectorHead width.val 0 (width.val/8) t ∧ xVectorOut t=s.regs.read 19 ∧
    t.mem=s.mem ∧ t.status=s.status ∧ t.regs.read 8=BitVec.ofNat 64 (8*(width.val/8)) ∧
    t.regs.read 19=s.regs.read 19 ∧ t.regs.read 20=s.regs.read 20 ∧ t.readVReg32 0=s.readVReg32 0 := by
  let a := execWords (callerXVectorSetupWords.take 3) s
  let b := execWords [0x3dc14d22] a
  let t := execWords (callerXVectorSetupWords.drop 4) b
  have R := x_setup_entry_cut s a b t rfl rfl rfl width hp hw hc hr hv writes
  have E : execWords callerXVectorSetupWords s=t := by
    unfold t b a
    conv => lhs; rw [show callerXVectorSetupWords=callerXVectorSetupWords.take 3++[0x3dc14d22]++callerXVectorSetupWords.drop 4 by decide]
    simp only [execWords,List.foldl_append]
  dsimp only
  rw [E]
  exact R

#print axioms x_vector_setup

end StereoApprox.Canonical
