import CanonicalCallerRowGeometry
import CanonicalCallerRowMinimum
import CanonicalCallerWVectorLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def callerGeometryEntry (s : State) : State :=
  execWords callerRowMinimumWords
    (execWords callerRowOutputSetupWords (execWords callerRowSourceSetupWords s))

def callerSourceSlots (s : State) : Memory :=
  (s.mem.write64 (s.sp+112#64) (rowMatStride s 22)).write64
    (s.sp+120#64) (rowMatBase s 22)

def callerGeometrySlots (s : State) : Memory :=
  ((callerSourceSlots s).write64 (s.sp+96#64) (rowMatStride s 27)).write64
    (s.sp+104#64) (rowMatBase s 27)

def RowPairSeparated (p base : BitVec 64) : Prop :=
  ∀ i<8, 16≤(p+BitVec.ofNat 64 i-base).toNat

private theorem pair_frame (mem : Memory) (base stride data p : BitVec 64)
    (h : 16≤(p-base).toNat) :
    ((mem.write64 base stride).write64 (base+8#64) data).read8 p=mem.read8 p := by
  apply row_geometry_pair_frame
  · omega
  · rw [show p-(base+8#64)=(p-base)-8#64 by bv_omega,BitVec.toNat_sub]
    have L := (p-base).isLt
    change 8≤(2^64-8+(p-base).toNat)%2^64
    omega

private theorem geometry_read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

private theorem pair_mono (mem : Memory) (p stride data : BitVec 64) :
    Typed.MemMono mem ((mem.write64 p stride).write64 (p+8#64) data) :=
  Typed.MemMono.trans (Typed.memMono_writeSized mem .X64 p stride)
    (Typed.memMono_writeSized (mem.write64 p stride) .X64 (p+8#64) data)

private theorem source_slots_mono (s : State) : Typed.MemMono s.mem (callerSourceSlots s) := by
  unfold callerSourceSlots
  rw [← show ∀ p : BitVec 64, p+112#64+8#64=p+120#64 by intro p; bv_omega]
  exact pair_mono _ _ _ _

private theorem geometry_slots_mono (s : State) : Typed.MemMono s.mem (callerGeometrySlots s) := by
  unfold callerGeometrySlots
  rw [← show ∀ p : BitVec 64, p+96#64+8#64=p+104#64 by intro p; bv_omega]
  exact (source_slots_mono s).trans (pair_mono _ _ _ _)

structure CallerRowGeometryInput (m : Fin 65536) (s : State) : Prop where
  pc : s.pc=0x1028b74
  align : s.spAligned=true
  width : ((s.regs.read 3).truncate 32).slt 1#32=false
  source : CallerMatReadable s 22
  output : CallerMatReadable s 27
  sourceStrideWrite : s.mem.canWrite (s.sp+112#64) 8=true
  sourceBaseWrite : s.mem.canWrite (s.sp+120#64) 8=true
  outputStrideWrite : s.mem.canWrite (s.sp+96#64) 8=true
  outputBaseWrite : s.mem.canWrite (s.sp+104#64) 8=true
  outputDataSep : RowPairSeparated (s.regs.read 27+16#64) (s.sp+112#64)
  outputStepPtrSep : RowPairSeparated (s.regs.read 27+72#64) (s.sp+112#64)
  outputStepSep : RowPairSeparated (s.mem.read64 (s.regs.read 27+72#64)) (s.sp+112#64)
  minRead : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true
  minValue : s.mem.read64 (s.regs.read 29+(-56#64))=signedDisparity64 (BitVec.ofNat 16 m.val)
  minSourceSep : RowPairSeparated (s.regs.read 29+(-56#64)) (s.sp+112#64)
  minOutputSep : RowPairSeparated (s.regs.read 29+(-56#64)) (s.sp+96#64)

private theorem source_slot_frame (s : State) (p : BitVec 64)
    (h : 16≤(p-(s.sp+112#64)).toNat) :
    (callerSourceSlots s).read8 p=s.mem.read8 p := by
  unfold callerSourceSlots
  rw [← show ∀ p : BitVec 64, p+112#64+8#64=p+120#64 by intro p; bv_omega]
  exact pair_frame _ _ _ _ _ h

private theorem output_slot_frame (s : State) (p : BitVec 64)
    (h : 16≤(p-(s.sp+96#64)).toNat) :
    (callerGeometrySlots s).read8 p=(callerSourceSlots s).read8 p := by
  unfold callerGeometrySlots
  rw [← show ∀ p : BitVec 64, p+96#64+8#64=p+104#64 by intro p; bv_omega]
  exact pair_frame _ _ _ _ _ h

theorem caller_geometry_slots_frame (s : State) (p : BitVec 64)
    (h0 : 16≤(p-(s.sp+112#64)).toNat)
    (h1 : 16≤(p-(s.sp+96#64)).toNat) :
    (callerGeometrySlots s).read8 p=s.mem.read8 p :=
  (output_slot_frame s p h1).trans (source_slot_frame s p h0)

private theorem geometry_stack_sep (s : State) (off : Nat) (h : off=112 ∨ off=120) :
    RowPairSeparated (s.sp+BitVec.ofNat 64 off) (s.sp+96#64) := by
  intro i hi
  have I : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with h|h <;> rcases I with I|I|I|I|I|I|I|I <;> rw [h,I] <;> bv_omega

theorem caller_geometry_slots_read (s : State) :
    (callerGeometrySlots s).read64 (s.sp+112#64)=rowMatStride s 22 ∧
    (callerGeometrySlots s).read64 (s.sp+120#64)=rowMatBase s 22 ∧
    (callerGeometrySlots s).read64 (s.sp+96#64)=rowMatStride s 27 ∧
    (callerGeometrySlots s).read64 (s.sp+104#64)=rowMatBase s 27 := by
  have A := row_geometry_read_pair s.mem (s.sp+112#64) (rowMatStride s 22) (rowMatBase s 22)
  have B := row_geometry_read_pair (callerSourceSlots s) (s.sp+96#64) (rowMatStride s 27) (rowMatBase s 27)
  rw [show ∀ p : BitVec 64, p+112#64+8#64=p+120#64 by intro p; bv_omega] at A
  rw [show ∀ p : BitVec 64, p+96#64+8#64=p+104#64 by intro p; bv_omega] at B
  have C (off : Nat) (h : off=112 ∨ off=120) :
      (callerGeometrySlots s).read64 (s.sp+BitVec.ofNat 64 off)=(callerSourceSlots s).read64 (s.sp+BitVec.ofNat 64 off) :=
    geometry_read64_frame _ _ _ (fun i hi => output_slot_frame s _ (geometry_stack_sep s off h i hi))
  exact ⟨(C 112 (Or.inl rfl)).trans A.1,(C 120 (Or.inr rfl)).trans A.2,B.1,B.2⟩

theorem caller_row_geometry_exact (s : State) (m : Fin 65536) (H : CallerRowGeometryInput m s) :
    let t := callerGeometryEntry s
    t.pc=0x1028ba0 ∧ t.sp=s.sp ∧ t.status=s.status ∧
    t.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val) ∧
    (∀ r : BitVec 5, r≠9 → r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠0 → t.readVReg128 r=s.readVReg128 r) ∧
    t.mem=callerGeometrySlots s ∧ Typed.MemMono s.mem t.mem := by
  let a := execWords callerRowSourceSetupWords s
  let b := execWords callerRowOutputSetupWords a
  let t := callerGeometryEntry s
  have A := caller_row_source_setup s H.pc H.source H.align H.sourceStrideWrite H.sourceBaseWrite
  obtain ⟨ap,asp,ar,av,ag,am⟩ := A
  have AM : a.mem=callerSourceSlots s := am
  have M : Typed.MemMono s.mem a.mem := by rw [AM]; exact source_slots_mono s
  have R (p : BitVec 64) (h : RowPairSeparated p (s.sp+112#64)) :
      a.mem.read64 p=s.mem.read64 p := by
    rw [AM]
    exact geometry_read64_frame _ _ _ (fun i hi => source_slot_frame s _ (h i hi))
  have r27 := ag 27 (by decide) (by decide)
  have r3 := ag 3 (by decide) (by decide)
  have aa : a.spAligned=true := by unfold State.spAligned; rw [asp]; exact H.align
  have aw : ((a.regs.read 3).truncate 32).slt 1#32=false := by rw [r3]; exact H.width
  have AO : CallerMatReadable a 27 := by
    refine ⟨?_,?_,?_⟩
    · rw [r27]; exact w_mono_read M _ _ H.output.dataRead
    · rw [r27]; exact w_mono_read M _ _ H.output.stepPtrRead
    · rw [r27,R _ H.outputStepPtrSep]; exact w_mono_read M _ _ H.output.stepRead
  have oa : rowMatBase a 27=rowMatBase s 27 := by unfold rowMatBase; rw [r27,R _ H.outputDataSep]
  have os : rowMatStride a 27=rowMatStride s 27 := by unfold rowMatStride; rw [r27,R _ H.outputStepPtrSep,R _ H.outputStepSep]
  have a0 : a.mem.canWrite (a.sp+96#64) 8=true := by rw [asp,w_mono_write M]; exact H.outputStrideWrite
  have a1 : a.mem.canWrite (a.sp+104#64) 8=true := by rw [asp,w_mono_write M]; exact H.outputBaseWrite
  have B := caller_row_output_setup a ap AO aa aw a0 a1
  obtain ⟨bp,bsp,br,bv,bg,bm⟩ := B
  have BM : b.mem=callerGeometrySlots s := by rw [bm,AM,asp,os,oa]; rfl
  have MM : Typed.MemMono s.mem b.mem := by rw [BM]; exact geometry_slots_mono s
  have r29 : b.regs.read 29=s.regs.read 29 := (bg 29 (by decide) (by decide)).trans (ag 29 (by decide) (by decide))
  have minRead : b.mem.canRead (b.regs.read 29+(-56#64)) 8=true := by rw [r29]; exact w_mono_read MM _ _ H.minRead
  have minValue : b.mem.read64 (b.regs.read 29+(-56#64))=signedDisparity64 (BitVec.ofNat 16 m.val) := by
    rw [BM,r29,geometry_read64_frame _ _ _ (fun i hi => caller_geometry_slots_frame s _ (H.minSourceSep i hi) (H.minOutputSep i hi))]
    exact H.minValue
  have C := caller_row_minimum_exact b m bp minRead minValue
  obtain ⟨minimum,tg,tsp,tm,tr,tp,tv⟩ := C
  change t.regs=b.regs at tg
  refine ⟨tp,tsp.trans (bsp.trans asp),tr.trans (br.trans ar),minimum,?_,?_,tm.trans BM,?_⟩
  · intro r h9 h10
    change t.regs.read r=_
    rw [tg]
    exact (bg r h9 h10).trans (ag r h9 h10)
  · intro r hr
    have V : b.vregs=s.vregs := bv.trans av
    exact (tv r hr).trans (congrArg (fun x => x.read r) V)
  · change Typed.MemMono s.mem t.mem
    change t.mem=b.mem at tm
    rw [tm]
    exact MM

#print axioms caller_geometry_slots_read
#print axioms caller_row_geometry_exact
end StereoApprox.Canonical
