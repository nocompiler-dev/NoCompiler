import CanonicalCallerRowGeometryCompose
import CanonicalReferenceControlFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem geometry_source_prefix (s : State) (H : CallerMatReadable s 22) (j : Fin 4) :
    let t := execWords (callerRowSourceSetupWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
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
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with h|h|h|h
  all_goals dsimp only; rw [h]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show callerRowSourceSetupWords.take 1=[0xf9400aca] by decide,A]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show callerRowSourceSetupWords.take 2=[0xf9400aca,0xf94026c9] by decide,exec_cons,A,B]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show callerRowSourceSetupWords.take 3=[0xf9400aca,0xf94026c9,0xf9400129] by decide,exec_cons,A,exec_cons,B,C]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

theorem caller_row_source_reach (s : State) (pc : s.pc=0x1028b74)
    (hr : s.status=.Running) (H : CallerMatReadable s 22)
    (code : ReferenceSliceCode s 0x1028b74 callerRowSourceSetupWords) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords callerRowSourceSetupWords s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028b74 _ hr code (by decide) (by decide)
  intro j
  have F := geometry_source_prefix s H ⟨j.val,by simpa [callerRowSourceSetupWords] using j.isLt⟩
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

private theorem geometry_output_prefix (s : State) (H : CallerMatReadable s 27) (j : Fin 5) :
    let t := execWords (callerRowOutputSetupWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := (s.writeReg64 (.gpr 10) (rowMatBase s 27)).advancePC
  let b := (a.writeReg64 (.gpr 9) (s.mem.read64 (s.regs.read 27+72#64))).advancePC
  let c := (b.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  let d := (c.writeReg64 (.gpr 9) (rowMatStride s 27)).advancePC
  have A : execWords [0xf9400b6a] s=a := row_geometry_load s _ 10 27 16 (by decide) (by decide) H.dataRead
  have B : execWords [0xf9402769] a=b := row_geometry_load a _ 9 27 72 (by decide) (by decide) H.stepPtrRead
  have C : execWords [0x7100047f] b=c := row_width_compare b
  have D : execWords [0xf9400129] c=d := by
    have E := row_geometry_load c 0xf9400129 9 9 0 (by decide) (by decide)
      (by change s.mem.canRead (s.mem.read64 (s.regs.read 27+72#64)+0#64) 8=true; rw [BitVec.add_zero]; exact H.stepRead)
    have P : c.regs.read 9+0#64=s.mem.read64 (s.regs.read 27+72#64) := by rw [BitVec.add_zero]; rfl
    exact E.trans (congrArg (fun p : BitVec 64 => (c.writeReg64 (.gpr 9) (c.mem.read64 p)).advancePC) P)
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by omega
  rcases J with h|h|h|h|h
  all_goals dsimp only; rw [h]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show callerRowOutputSetupWords.take 1=[0xf9400b6a] by decide,A]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show callerRowOutputSetupWords.take 2=[0xf9400b6a,0xf9402769] by decide,exec_cons,A,B]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show callerRowOutputSetupWords.take 3=[0xf9400b6a,0xf9402769,0x7100047f] by decide,exec_cons,A,exec_cons,B,C]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩
  · rw [show callerRowOutputSetupWords.take 4=[0xf9400b6a,0xf9402769,0x7100047f,0xf9400129] by decide,
      exec_cons,A,exec_cons,B,exec_cons,C,D]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64=_; bv_omega⟩

theorem caller_row_output_prefix_reach (s : State) (pc : s.pc=0x1028b84)
    (hr : s.status=.Running) (H : CallerMatReadable s 27)
    (code : ReferenceSliceCode s 0x1028b84 (callerRowOutputSetupWords.take 5)) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=execWords (callerRowOutputSetupWords.take 5) s) s := by
  apply fetched_trace
  apply reference_slice_fetch s 0x1028b84 _ hr code (by decide) (by decide)
  intro j
  have F := geometry_output_prefix s H ⟨j.val,by simpa [callerRowOutputSetupWords] using j.isLt⟩
  have J : j.val≤5 := by have H : j.val<5 := j.isLt; omega
  simp only [List.take_take,Nat.min_eq_left J]
  exact ⟨F.1,F.2.1,F.2.2.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*j.val)) pc)⟩

#print axioms caller_row_source_reach
#print axioms caller_row_output_prefix_reach
structure CallerGeometryCode (s : State) : Prop where
  source : ReferenceSliceCode s 0x1028b74 callerRowSourceSetupWords
  output : ReferenceSliceCode s 0x1028b84 (callerRowOutputSetupWords.take 5)
  branch : ReferenceSliceCode s 0x1028b98 [0x540009cb]
  minimum : ReferenceSliceCode s 0x1028b9c callerRowMinimumWords

def CallerGeometryCodeSeparated (s : State) : Prop :=
  ∀ p, s.mem.canExec p 4=true → ∀ i<4,
    16≤(p+BitVec.ofNat 64 i-(s.sp+112#64)).toNat ∧
    16≤(p+BitVec.ofNat 64 i-(s.sp+96#64)).toNat

private theorem caller_row_geometry_reach_cut (s a b q : State)
    (ae : a=execWords callerRowSourceSetupWords s)
    (be : b=execWords callerRowOutputSetupWords a)
    (qe : q=execWords (callerRowOutputSetupWords.take 5) a) (m : Fin 65536)
    (H : CallerRowGeometryInput m s) (hr : s.status=.Running)
    (code : CallerGeometryCode s) (sep : CallerGeometryCodeSeparated s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=callerGeometryEntry s) s := by
  have A := caller_row_source_setup s H.pc H.source H.align H.sourceStrideWrite H.sourceBaseWrite
  rw [← ae] at A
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
  have Q := caller_row_output_prefix a ap AO aa a0 a1
  rw [← qe] at Q
  obtain ⟨qp,qsp,qr,qv,qg,qm,qflags⟩ := Q
  have QM : q.mem=callerGeometrySlots s := by rw [qm,AM,asp,os,oa]; rfl
  have MQ : Typed.MemMono s.mem q.mem := by rw [QM]; exact geometry_slots_mono s
  have B := caller_row_output_setup a ap AO aa aw a0 a1
  rw [← be] at B
  obtain ⟨bp,bsp,br,bv,bg,bm⟩ := B
  have BM : b.mem=callerGeometrySlots s := by rw [bm,AM,asp,os,oa]; rfl
  have MB : Typed.MemMono s.mem b.mem := by rw [BM]; exact geometry_slots_mono s
  have S (base : BitVec 64) (ws : List (BitVec 32)) (C : ReferenceSliceCode s base ws) :
      ReferenceSliceCode a base ws := by
    intro j
    let p := base+BitVec.ofNat 64 (4*j.val)
    have D := read32_preserved a.mem s.mem p (fun i hi => by
      rw [AM]; exact source_slot_frame s _ (sep p (C j).2 i hi).1)
    have X := Adequacy.canExec_congr (m:=s.mem) (m':=a.mem) M.1 p 4
    exact ⟨D.trans (C j).1,X.trans (C j).2⟩
  have T (u : State) (um : u.mem=callerGeometrySlots s) (mono : Typed.MemMono s.mem u.mem)
      (base : BitVec 64) (ws : List (BitVec 32)) (C : ReferenceSliceCode s base ws) :
      ReferenceSliceCode u base ws := by
    intro j
    let p := base+BitVec.ofNat 64 (4*j.val)
    have D := read32_preserved u.mem s.mem p (fun i hi => by
      rw [um]; exact caller_geometry_slots_frame s _ (sep p (C j).2 i hi).1 (sep p (C j).2 i hi).2)
    have X := Adequacy.canExec_congr (m:=s.mem) (m':=u.mem) mono.1 p 4
    exact ⟨D.trans (C j).1,X.trans (C j).2⟩
  have RA := caller_row_source_reach s H.pc hr H.source code.source
  have RQ := caller_row_output_prefix_reach a ap (ar.trans hr) AO (S _ _ code.output)
  have RB : FetchTrace [0x540009cb] q := by
    apply reference_slice_fetch q 0x1028b98 _ (qr.trans (ar.trans hr)) (T q QM MQ _ _ code.branch) (by decide) (by decide)
    intro j
    have J : j.val=0 := by have H : j.val<1 := j.isLt; omega
    rw [J]; exact ⟨rfl,rfl,qp⟩
  have RM := caller_row_minimum_reach b bp (br.trans (ar.trans hr)) (T b BM MB _ _ code.minimum)
  have E : b=execWords [0x540009cb] q := by
    rw [be,qe]
    rw [← exec_append]
    rfl
  apply Core.Reach.trans RA
  intro u hu
  rw [← ae] at hu
  subst u
  apply Core.Reach.trans RQ
  intro u hu
  rw [← qe] at hu
  subst u
  apply Core.Reach.trans (fetched_trace _ q RB)
  intro u hu
  rw [← E] at hu
  subst u
  have Z : callerGeometryEntry s=execWords callerRowMinimumWords b := by unfold callerGeometryEntry; rw [← ae,← be]
  rw [Z]
  exact RM

theorem caller_row_geometry_reach (s : State) (m : Fin 65536)
    (H : CallerRowGeometryInput m s) (hr : s.status=.Running)
    (code : CallerGeometryCode s) (sep : CallerGeometryCodeSeparated s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=callerGeometryEntry s) s := by
  let a := execWords callerRowSourceSetupWords s
  let b := execWords callerRowOutputSetupWords a
  let q := execWords (callerRowOutputSetupWords.take 5) a
  exact caller_row_geometry_reach_cut s a b q rfl rfl rfl m H hr code sep

#print axioms caller_row_geometry_reach

end StereoApprox.Canonical
