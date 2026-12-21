import CanonicalReferenceSetup
import CanonicalVectorRun

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The initial reference stack and scalar constants at PC 0x158158. -/
structure ReferenceRowConstants (s : Arm64.State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) : Prop where
  aligned : s.spAligned=true
  qRead : ∀ p∈referenceQPairs, s.mem.canRead (s.sp+p.2.2.2) 8=true ∧
    s.mem.canRead (s.sp+p.2.2.2+8#64) 8=true
  minimumRead : s.mem.canRead (s.sp+192#64) 8=true
  yIndex : (s.regs.read 24).truncate 32=BitVec.ofNat 32 y.val
  q0 : s.readVReg64 8=0
  one : s.readVReg64 9=0x3ff0000000000000
  q00 : s.mem.read64 (s.sp+224#64)=0x3ff0000000000000
  q01 : s.mem.read64 (s.sp+232#64)=0
  q02 : s.mem.read64 (s.sp+240#64)=0
  q03 : s.mem.read64 (s.sp+248#64)=center64 width.val
  q10 : s.mem.read64 (s.sp+256#64)=0
  q11 : s.mem.read64 (s.sp+264#64)=0x3ff0000000000000
  q12 : s.mem.read64 (s.sp+272#64)=0
  q13 : s.mem.read64 (s.sp+280#64)=center64 height.val
  q20 : s.mem.read64 (s.sp+288#64)=0
  q21 : s.mem.read64 (s.sp+296#64)=0
  q22 : s.mem.read64 (s.sp+304#64)=0
  q23 : s.mem.read64 (s.sp+312#64)=0x408f400000000000
  q30 : s.mem.read64 (s.sp+320#64)=0
  q31 : s.mem.read64 (s.sp+328#64)=0
  q32 : s.mem.read64 (s.sp+336#64)=0x4024000000000000
  q33 : s.mem.read64 (s.sp+344#64)=0
  minimum : s.mem.read64 (s.sp+192#64)=evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
  epsilon : s.regs.read 16=epsilon64
  bigZ : (s.regs.read 17).truncate 32=0x461c4000

/-- Actual reference row constant initialization including the measured
width-one branch, prior to alias checks or scalar-only setup. -/
theorem reference_row_constants (s : Arm64.State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) (pc : s.pc=0x158158#64)
    (C : ReferenceRowConstants s width height y m) :
    let t := execWords standardRowConstantsWords s
    ScalarTailConstants t width height y m ∧ t.readVReg64 9=0x3ff0000000000000 ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧
    t.pc=(if (s.regs.read 26).truncate 32=1#32 then 0x1581a8#64 else 0x158188#64) := by
  let a := execWords [0x1e630300] s
  let b := execWords ((standardRowConstantsWords.drop 1).take 8) a
  let t := execWords (standardRowConstantsWords.drop 9) b
  have A := reference_row_y s y C.yIndex
  have aAlign : a.spAligned=true := by unfold State.spAligned; rw [A.2.2.2.1]; exact C.aligned
  have aRead : ∀ p∈referenceQPairs, a.mem.canRead (a.sp+p.2.2.2) 8=true ∧
    a.mem.canRead (a.sp+p.2.2.2+8#64) 8=true := by
    intro p hp
    rw [A.2.1,A.2.2.2.1]
    exact C.qRead p hp
  have B := reference_q_loaded_values a aAlign aRead
  obtain ⟨q00,q01,q02,q03,q10,q11,q12,q13,q20,q21,q22,q23,q30,q31,q32,q33,bmem,bregs,bsp,bstatus,bpc⟩ := B
  have L := reference_q_loads_live a aAlign aRead
  have bAlign : b.spAligned=true := by unfold State.spAligned; rw [bsp,A.2.2.2.1]; exact C.aligned
  have bRead : b.mem.canRead (b.sp+192#64) 8=true := by
    rw [bmem,bsp,A.2.1,A.2.2.2.1]; exact C.minimumRead
  have D := reference_minimum_dispatch b bAlign bRead
  have F := reference_minimum_dispatch_live b bAlign bRead
  have EQ : execWords standardRowConstantsWords s=t := by
    rw [show standardRowConstantsWords=[0x1e630300] ++ (standardRowConstantsWords.drop 1).take 8 ++
      standardRowConstantsWords.drop 9 by decide,List.append_assoc,exec_append,exec_append]
  have mem : t.mem=s.mem := D.2.1.trans (bmem.trans A.2.1)
  have regs : t.regs=s.regs := D.2.2.1.trans (bregs.trans A.2.2.1)
  have sp : t.sp=s.sp := F.1.trans (bsp.trans A.2.2.2.1)
  dsimp only
  rw [EQ]
  refine ⟨?_,?_,mem,regs,sp,?_⟩
  · constructor
    · rw [F.2.2 0 (by decide),L.1]; exact A.1
    · rw [F.2.2 8 (by decide),L.2.1,reference_row_y_live s 8 (by decide)]; exact C.q0
    · rw [F.2.2 1 (by decide),q00,A.2.1,A.2.2.2.1]; exact C.q00
    · rw [F.2.2 2 (by decide),q01,A.2.1,A.2.2.2.1]; exact C.q01
    · rw [F.2.2 3 (by decide),q02,A.2.1,A.2.2.2.1]; exact C.q02
    · rw [F.2.2 4 (by decide),q03,A.2.1,A.2.2.2.1]; exact C.q03
    · rw [F.2.2 5 (by decide),q10,A.2.1,A.2.2.2.1]; exact C.q10
    · rw [F.2.2 6 (by decide),q11,A.2.1,A.2.2.2.1]; exact C.q11
    · rw [F.2.2 7 (by decide),q12,A.2.1,A.2.2.2.1]; exact C.q12
    · rw [F.2.2 16 (by decide),q13,A.2.1,A.2.2.2.1]; exact C.q13
    · rw [F.2.2 17 (by decide),q20,A.2.1,A.2.2.2.1]; exact C.q20
    · rw [F.2.2 18 (by decide),q21,A.2.1,A.2.2.2.1]; exact C.q21
    · rw [F.2.2 19 (by decide),q22,A.2.1,A.2.2.2.1]; exact C.q22
    · rw [F.2.2 20 (by decide),q23,A.2.1,A.2.2.2.1]; exact C.q23
    · rw [F.2.2 21 (by decide),q30,A.2.1,A.2.2.2.1]; exact C.q30
    · rw [F.2.2 22 (by decide),q31,A.2.1,A.2.2.2.1]; exact C.q31
    · rw [F.2.2 23 (by decide),q32,A.2.1,A.2.2.2.1]; exact C.q32
    · rw [F.2.2 24 (by decide),q33,A.2.1,A.2.2.2.1]; exact C.q33
    · rw [D.1,bmem,bsp,A.2.1,A.2.2.2.1]; exact C.minimum
    · rw [regs]; exact C.epsilon
    · rw [regs]; exact C.bigZ
  · rw [F.2.2 9 (by decide),L.2.2,reference_row_y_live s 9 (by decide)]; exact C.one
  · rw [D.2.2.2,bregs,A.2.2.1,bpc,A.2.2.2.2,pc]
    split <;> decide

end StereoApprox.Canonical
