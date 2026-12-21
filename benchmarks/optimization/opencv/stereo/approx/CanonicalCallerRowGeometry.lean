import CanonicalCallerELF
import RowSetup
import NoCompiler.ISA.AArch64.Rel.VecMem

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Measured cv::Mat data and step pointer fields. -/
def rowMatBase (s : State) (r : BitVec 5) : BitVec 64 :=
  s.mem.read64 (s.regs.read r+16#64)

def rowMatStride (s : State) (r : BitVec 5) : BitVec 64 :=
  s.mem.read64 (s.mem.read64 (s.regs.read r+72#64))

theorem row_geometry_load (s : State) (word : BitVec 32) (rt rn : BitVec 5)
    (off : BitVec 64)
    (hd : Arm64.decode word=some (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)))
    (hrn : rn≠31) (h : s.mem.canRead (s.regs.read rn+off) 8=true) :
    execWords [word] s=(s.writeReg64 (.gpr rt) (s.mem.read64 (s.regs.read rn+off))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change execLdr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off) s=_
  unfold execLdr
  have R : s.readReg64 (.gpr rn)=s.regs.read rn := by
    change (if rn==31#5 then 0#64 else s.regs.read rn)=_
    rw [show (rn==31#5)=false from Bool.eq_false_iff.mpr (fun h => hrn (beq_iff_eq.mp h))]
    rfl
  change (if !(s.mem.canRead (s.readReg64 (.gpr rn)+off) 8) then _ else _)=_
  rw [R]
  change (if !(s.mem.canRead (s.regs.read rn+off) 8) then _ else _)=_
  rw [h]
  rfl

theorem row_geometry_pair_store (s : State) (word : BitVec 32) (off : BitVec 64)
    (hd : Arm64.decode word=some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp off)))
    (ha : s.spAligned=true)
    (h0 : s.mem.canWrite (s.sp+off) 8=true)
    (h1 : s.mem.canWrite (s.sp+off+8#64) 8=true) :
    execWords [word] s=(s.setMem ((s.mem.write64 (s.sp+off) (s.regs.read 9)).write64
      (s.sp+off+8#64) (s.regs.read 10))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change execStp .W64 (.gpr 9) (.gpr 10) (.Offset .sp off) s=_
  unfold execStp
  change (if !s.spAligned then _ else if !(s.mem.canWrite (s.sp+off) 8 &&
    s.mem.canWrite (s.sp+off+8#64) 8) then _ else _)=_
  simp only [ha,h0,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

theorem row_geometry_read_pair (mem : Memory) (p stride base : BitVec 64) :
    let t := (mem.write64 p stride).write64 (p+8#64) base
    t.read64 p=stride ∧ t.read64 (p+8#64)=base := by
  open NoCompiler.ISA.AArch64.Rel in
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [← readLE_view8,view_write64,NoCompiler.Rel.readLE_writeLE_out,view_write64,
      NoCompiler.readLE_writeLE_same _ _ _ (by decide)]
    · exact Nat.mod_eq_of_lt stride.isLt
    · intro i hi
      have I : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases I with I|I|I|I|I|I|I|I <;> rw [I] <;> bv_omega
  · rw [← readLE_view8,view_write64,NoCompiler.readLE_writeLE_same _ _ _ (by decide)]
    exact Nat.mod_eq_of_lt base.isLt

theorem row_geometry_pair_frame (mem : Memory) (p stride base a : BitVec 64)
    (h0 : 8≤(a-p).toNat) (h1 : 8≤(a-(p+8#64)).toNat) :
    ((mem.write64 p stride).write64 (p+8#64) base).read8 a=mem.read8 a := by
  open NoCompiler.ISA.AArch64.Rel in
  change view ((mem.write64 p stride).write64 (p+8#64) base) a=view mem a
  rw [NoCompiler.ISA.AArch64.Rel.view_write64,NoCompiler.ISA.AArch64.Rel.view_write64,
    NoCompiler.writeLE_other,NoCompiler.writeLE_other]
  · exact h0
  · exact h1

structure CallerMatReadable (s : State) (r : BitVec 5) : Prop where
  dataRead : s.mem.canRead (s.regs.read r+16#64) 8=true
  stepPtrRead : s.mem.canRead (s.regs.read r+72#64) 8=true
  stepRead : s.mem.canRead (s.mem.read64 (s.regs.read r+72#64)) 8=true

theorem caller_row_source_setup (s : State) (pc : s.pc=0x1028b74)
    (H : CallerMatReadable s 22) (ha : s.spAligned=true)
    (h0 : s.mem.canWrite (s.sp+112#64) 8=true)
    (h1 : s.mem.canWrite (s.sp+120#64) 8=true) :
    let t := execWords callerRowSourceSetupWords s
    t.pc=0x1028b84 ∧ t.sp=s.sp ∧ t.status=s.status ∧ t.vregs=s.vregs ∧
    (∀ r : BitVec 5, r≠9 → r≠10 → t.regs.read r=s.regs.read r) ∧
    t.mem=(s.mem.write64 (s.sp+112#64) (rowMatStride s 22)).write64
      (s.sp+120#64) (rowMatBase s 22) := by
  let a := (s.writeReg64 (.gpr 10) (rowMatBase s 22)).advancePC
  let b := (a.writeReg64 (.gpr 9) (s.mem.read64 (s.regs.read 22+72#64))).advancePC
  let c := (b.writeReg64 (.gpr 9) (rowMatStride s 22)).advancePC
  have A : execWords [0xf9400aca] s=a := row_geometry_load s _ 10 22 16 (by decide) (by decide) H.dataRead
  have B : execWords [0xf94026c9] a=b := row_geometry_load a _ 9 22 72 (by decide) (by decide) H.stepPtrRead
  have C : execWords [0xf9400129] b=c := by
    have E := row_geometry_load b 0xf9400129 9 9 0 (by decide) (by decide)
      (by change s.mem.canRead (s.mem.read64 (s.regs.read 22+72#64)+0#64) 8=true; rw [BitVec.add_zero]; exact H.stepRead)
    have P : b.regs.read 9+0#64=s.mem.read64 (s.regs.read 22+72#64) := by rw [BitVec.add_zero]; rfl
    exact E.trans (congrArg (fun p : BitVec 64 => (b.writeReg64 (.gpr 9) (b.mem.read64 p)).advancePC) P)
  have D : execWords [0xa9072be9] c=(c.setMem ((s.mem.write64 (s.sp+112#64) (rowMatStride s 22)).write64
      (s.sp+120#64) (rowMatBase s 22))).advancePC := by
    have E := row_geometry_pair_store c 0xa9072be9 112 (by decide) ha h0
      (by change s.mem.canWrite (s.sp+112#64+8#64) 8=true; rw [show ∀ p : BitVec 64, p+112#64+8#64=p+120#64 by intro p; bv_omega]; exact h1)
    have P : c.sp+112#64+8#64=s.sp+120#64 := by change s.sp+112#64+8#64=_; bv_omega
    exact E.trans (congrArg (fun p : BitVec 64 => (c.setMem ((s.mem.write64 (s.sp+112#64) (rowMatStride s 22)).write64 p (rowMatBase s 22))).advancePC) P)
  dsimp only
  rw [show callerRowSourceSetupWords=[0xf9400aca,0xf94026c9,0xf9400129,0xa9072be9] by decide,exec_cons,A,exec_cons,B,exec_cons,C,D]
  refine ⟨?_,rfl,rfl,rfl,?_,rfl⟩
  · change s.pc+4#64+4#64+4#64+4#64=_
    rw [pc]; decide
  · intro r h9 h10
    change (if r=9 then _ else if r=9 then _ else if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h9,ite_eq_right h9,ite_eq_right h10]

theorem row_width_compare (s : State) :
    execWords [0x7100047f] s=(s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 3) 1 false s=_
  have H : (s.readReg .W32 (.gpr 3)).truncate 32=(s.regs.read 3).truncate 32 := by
    change (((s.regs.read 3).truncate 32).zeroExtend 64).truncate 32=_
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

theorem caller_row_output_prefix (s : State) (pc : s.pc=0x1028b84)
    (H : CallerMatReadable s 27) (ha : s.spAligned=true)
    (h0 : s.mem.canWrite (s.sp+96#64) 8=true)
    (h1 : s.mem.canWrite (s.sp+104#64) 8=true) :
    let t := execWords (callerRowOutputSetupWords.take 5) s
    t.pc=0x1028b98 ∧ t.sp=s.sp ∧ t.status=s.status ∧ t.vregs=s.vregs ∧
    (∀ r : BitVec 5, r≠9 → r≠10 → t.regs.read r=s.regs.read r) ∧
    t.mem=(s.mem.write64 (s.sp+96#64) (rowMatStride s 27)).write64
      (s.sp+104#64) (rowMatBase s 27) ∧
    t.pstate=(AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2 := by
  let a := (s.writeReg64 (.gpr 10) (rowMatBase s 27)).advancePC
  let b := (a.writeReg64 (.gpr 9) (s.mem.read64 (s.regs.read 27+72#64))).advancePC
  let c := (b.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  let d := (c.writeReg64 (.gpr 9) (rowMatStride s 27)).advancePC
  let e := (d.setMem ((s.mem.write64 (s.sp+96#64) (rowMatStride s 27)).write64
      (s.sp+104#64) (rowMatBase s 27))).advancePC
  have A : execWords [0xf9400b6a] s=a := row_geometry_load s _ 10 27 16 (by decide) (by decide) H.dataRead
  have B : execWords [0xf9402769] a=b := row_geometry_load a _ 9 27 72 (by decide) (by decide) H.stepPtrRead
  have C : execWords [0x7100047f] b=c := row_width_compare b
  have D : execWords [0xf9400129] c=d := by
    have E := row_geometry_load c 0xf9400129 9 9 0 (by decide) (by decide)
      (by change s.mem.canRead (s.mem.read64 (s.regs.read 27+72#64)+0#64) 8=true; rw [BitVec.add_zero]; exact H.stepRead)
    have P : c.regs.read 9+0#64=s.mem.read64 (s.regs.read 27+72#64) := by rw [BitVec.add_zero]; rfl
    exact E.trans (congrArg (fun p : BitVec 64 => (c.writeReg64 (.gpr 9) (c.mem.read64 p)).advancePC) P)
  have E : execWords [0xa9062be9] d=e := by
    have L := row_geometry_pair_store d 0xa9062be9 96 (by decide) ha h0
      (by change s.mem.canWrite (s.sp+96#64+8#64) 8=true; rw [show ∀ p : BitVec 64, p+96#64+8#64=p+104#64 by intro p; bv_omega]; exact h1)
    have P : d.sp+96#64+8#64=s.sp+104#64 := by change s.sp+96#64+8#64=_; bv_omega
    exact L.trans (congrArg (fun p : BitVec 64 => (d.setMem ((s.mem.write64 (s.sp+96#64) (rowMatStride s 27)).write64 p (rowMatBase s 27))).advancePC) P)
  dsimp only
  rw [show callerRowOutputSetupWords.take 5=[0xf9400b6a,0xf9402769,0x7100047f,0xf9400129,0xa9062be9] by decide,
    exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,E]
  refine ⟨?_,rfl,rfl,rfl,?_,rfl,rfl⟩
  · change s.pc+4#64+4#64+4#64+4#64+4#64=_
    rw [pc]; decide
  · intro r h9 h10
    change (if r=9 then _ else if r=9 then _ else if r=10 then _ else s.regs.read r)=_
    rw [ite_eq_right h9,ite_eq_right h9,ite_eq_right h10]

theorem caller_row_output_setup (s : State) (pc : s.pc=0x1028b84)
    (H : CallerMatReadable s 27) (ha : s.spAligned=true)
    (hw : ((s.regs.read 3).truncate 32).slt 1#32=false)
    (h0 : s.mem.canWrite (s.sp+96#64) 8=true)
    (h1 : s.mem.canWrite (s.sp+104#64) 8=true) :
    let t := execWords callerRowOutputSetupWords s
    t.pc=0x1028b9c ∧ t.sp=s.sp ∧ t.status=s.status ∧ t.vregs=s.vregs ∧
    (∀ r : BitVec 5, r≠9 → r≠10 → t.regs.read r=s.regs.read r) ∧
    t.mem=(s.mem.write64 (s.sp+96#64) (rowMatStride s 27)).write64
      (s.sp+104#64) (rowMatBase s 27) := by
  let a := execWords (callerRowOutputSetupWords.take 5) s
  have A := caller_row_output_prefix s pc H ha h0 h1
  obtain ⟨ap,asp,ar,av,ag,am,flags⟩ := A
  have J : execWords [0x540009cb] a=a.advancePC := by
    change (if ConditionHolds .LT a.pstate then _ else _)=_
    change a.pstate=(AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2 at flags
    rw [flags,cmp_one_lt,hw]
    rfl
  have E : execWords callerRowOutputSetupWords s=execWords [0x540009cb] a := by
    unfold a
    rw [← exec_append]
    rfl
  dsimp only
  rw [E,J]
  exact ⟨by change a.pc+4#64=_; rw [ap]; decide,asp,ar,av,ag,am⟩

#print axioms row_geometry_read_pair
#print axioms row_geometry_pair_frame
#print axioms caller_row_source_setup
#print axioms caller_row_output_prefix
#print axioms caller_row_output_setup
end StereoApprox.Canonical
