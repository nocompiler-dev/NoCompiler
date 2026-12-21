import RowScalarBlock
import NoCompiler.ISA.AArch64.Rel.Lemmas
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store

/-! Row-loop write footprints, live values and decoded counter/branch steps. -/
namespace StereoApprox.Row
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

structure BlockFrame (s t : Arm64.State) (wreg xreg outreg : BitVec 5)
    (inputBytes outputBytes pcBytes : BitVec 64) (outputBase : BitVec 64) : Prop where
  regs : t.regs = ((s.regs.write wreg (s.regs.read wreg+inputBytes)).write xreg
    (s.regs.read xreg+inputBytes)).write outreg (s.regs.read outreg+outputBytes)
  pc : t.pc = s.pc+pcBytes
  status : t.status = s.status
  live : ∀ j : BitVec 5, (j=0 ∨ j=1 ∨ j=2) → t.readVReg128 j = s.readVReg128 j
  other : ∀ p, outputBytes.toNat ≤ (p-outputBase).toNat → t.mem.read8 p = s.mem.read8 p

private theorem store_reg_read (f : RegFile) (r d : BitVec 5) (v : BitVec 64) :
    (f.write d v).read r = if r=d then v else f.read r := rfl

/-- Store projections in isolation, so composition does not expand the arithmetic state. -/
theorem vector_store_frame (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 12) 48 = true) :
    let t := execWords [0x4c9f4985] s
    t.regs = s.regs.write 12 (s.regs.read 12+48#64) ∧ t.pc = s.pc+4#64 ∧
    t.status = s.status ∧ t.vregs = s.vregs ∧ t.mem = storedXYZ s := by
  rw [vector_store_effect s h]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem vector64_block_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true) :
    BlockFrame s (execWords vector64Block s) 10 11 12 16 48 84 (s.regs.read 12) := by
  let t := execWords vector64Body s
  let u := execWords [0x4c9f4985] t
  have ht := vector64_body_frame s hw hx
  have hregs : t.regs = (s.regs.write 10 (s.regs.read 10+16#64)).write 11 (s.regs.read 11+16#64) := ht.2.1
  have hreg : t.regs.read 12 = s.regs.read 12 := (congrArg (fun f : RegFile => f.read 12) hregs).trans (by rfl)
  have hmem : t.mem = s.mem := ht.1
  have hp : t.mem.canWrite (t.regs.read 12) 48 = true := by rw [hmem,hreg]; exact ho
  have hf := vector_store_frame t hp
  have hu : BlockFrame s u 10 11 12 16 48 84 (s.regs.read 12) := by
    refine ⟨?_, ?_, hf.2.2.1.trans ht.2.2.2, ?_, ?_⟩
    · exact hf.1.trans ((congrArg (fun f => f.write 12 (t.regs.read 12+48#64)) hregs).trans (congrArg (fun v => ((s.regs.write 10 (s.regs.read 10+16#64)).write 11 (s.regs.read 11+16#64)).write 12 (v+48#64)) hreg))
    · exact hf.2.1.trans ((congrArg (fun pc => pc+4#64) ht.2.2.1).trans (by rw [BitVec.add_assoc]; rfl))
    · intro j hj
      exact (congrArg (fun f : VRegFile => f.read j) hf.2.2.2.1).trans (vector64_body_live s j hj hw hx)
    · intro p hp'
      have h1 := congrArg (fun m : Arm64.Memory => m.read8 p) hf.2.2.2.2
      exact h1.trans ((store_other_byte t p (by rw [hreg]; exact hp')).trans (congrArg (fun m => m.read8 p) hmem))
  exact Eq.mpr (congrArg (fun v => BlockFrame s v 10 11 12 16 48 84 (s.regs.read 12)) (exec_append vector64Body [0x4c9f4985] s)) hu

private theorem write128_mono (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    NoCompiler.ISA.AArch64.Typed.MemMono m (m.write128 a v) :=
  (NoCompiler.ISA.AArch64.Typed.memMono_writeSized m .X64 a (v.extractLsb' 0 64)).trans
    (NoCompiler.ISA.AArch64.Typed.memMono_writeSized _ .X64 (a+8#64) (v.extractLsb' 64 64))

private theorem store_regs_mono (rd : BitVec 5 → BitVec 128) (n : Nat)
    (r : BitVec 5) (a : BitVec 64) (m : Memory) :
    NoCompiler.ISA.AArch64.Typed.MemMono m (simdStoreRegs .Q128 rd n r a m) := by
  induction n generalizing r a m with
  | zero => exact NoCompiler.ISA.AArch64.Typed.MemMono.refl _
  | succ n ih =>
    exact (write128_mono m a (rd r)).trans (ih (r+1#5) (a+16#64) (m.write128 a (rd r)))

theorem vector64_block_mono (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords vector64Block s).mem := by
  let t := execWords vector64Body s
  have H := vector64_body_frame s hw hx
  have R : t.regs.read 12=s.regs.read 12 := by rw [H.2.1]; rfl
  have p : t.mem.canWrite (t.regs.read 12) 48 = true := by rw [H.1,R]; exact ho
  have F := vector_store_frame t p
  rw [show vector64Block=vector64Body++[0x4c9f4985] by decide,exec_append]
  change NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords [0x4c9f4985] t).mem
  rw [F.2.2.2.2,← H.1]
  exact store_regs_mono _ 3 5 _ _

theorem vector32_block_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true) :
    BlockFrame s (execWords vector32Block s) 10 11 12 16 48 28 (s.regs.read 12) := by
  let t := execWords vector32Body s
  let u := execWords [0x4c9f4985] t
  have ht := vector32_body_frame s hw hx
  have hregs : t.regs = (s.regs.write 10 (s.regs.read 10+16#64)).write 11 (s.regs.read 11+16#64) := ht.2.1
  have hreg : t.regs.read 12 = s.regs.read 12 := (congrArg (fun f : RegFile => f.read 12) hregs).trans (by rfl)
  have hmem : t.mem = s.mem := ht.1
  have hp : t.mem.canWrite (t.regs.read 12) 48 = true := by rw [hmem,hreg]; exact ho
  have hf := vector_store_frame t hp
  have hu : BlockFrame s u 10 11 12 16 48 28 (s.regs.read 12) := by
    refine ⟨?_, ?_, hf.2.2.1.trans ht.2.2.2, ?_, ?_⟩
    · exact hf.1.trans ((congrArg (fun f => f.write 12 (t.regs.read 12+48#64)) hregs).trans (congrArg (fun v => ((s.regs.write 10 (s.regs.read 10+16#64)).write 11 (s.regs.read 11+16#64)).write 12 (v+48#64)) hreg))
    · exact hf.2.1.trans ((congrArg (fun pc => pc+4#64) ht.2.2.1).trans (by rw [BitVec.add_assoc]; rfl))
    · intro j hj
      exact (congrArg (fun f : VRegFile => f.read j) hf.2.2.2.1).trans (vector32_body_live s j hj hw hx)
    · intro p hp'
      have h1 := congrArg (fun m : Arm64.Memory => m.read8 p) hf.2.2.2.2
      exact h1.trans ((store_other_byte t p (by rw [hreg]; exact hp')).trans (congrArg (fun m => m.read8 p) hmem))
  exact Eq.mpr (congrArg (fun v => BlockFrame s v 10 11 12 16 48 28 (s.regs.read 12)) (exec_append vector32Body [0x4c9f4985] s)) hu

theorem scalar64_store_frame (s : Arm64.State) (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true) (h1 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    let t := execWords scalar64Store s
    t.regs = s.regs.write 11 (s.regs.read 11+12#64) ∧ t.pc = s.pc+8#64 ∧
    t.status = s.status ∧ t.vregs = s.vregs ∧ t.mem = stored64 s := by
  rw [scalar64_store_effect s h0 h1]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem scalar64_block_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true)
    (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true) (h1 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    BlockFrame s (execWords scalar64Block s) 12 10 11 4 12 48 (s.regs.read 11+(-8#64)) := by
  let t := execWords scalar64Body s
  let u := execWords scalar64Store t
  have ht := scalar64_body_frame s hw hx
  have hregs : t.regs = (s.regs.write 12 (s.regs.read 12+4#64)).write 10 (s.regs.read 10+4#64) := ht.2.1
  have hreg : t.regs.read 11 = s.regs.read 11 := (congrArg (fun f : RegFile => f.read 11) hregs).trans (by rfl)
  have hmem : t.mem = s.mem := ht.1
  have p0 : t.mem.canWrite (t.regs.read 11+(-8#64)) 8 = true := by rw [hmem,hreg]; exact h0
  have p1 : t.mem.canWrite (t.regs.read 11) 4 = true := by rw [hmem,hreg]; exact h1
  have hf := scalar64_store_frame t p0 p1
  have hu : BlockFrame s u 12 10 11 4 12 48 (s.regs.read 11+(-8#64)) := by
    refine ⟨?_, ?_, hf.2.2.1.trans ht.2.2.2, ?_, ?_⟩
    · exact hf.1.trans ((congrArg (fun f => f.write 11 (t.regs.read 11+12#64)) hregs).trans
        (congrArg (fun v => ((s.regs.write 12 (s.regs.read 12+4#64)).write 10 (s.regs.read 10+4#64)).write 11 (v+12#64)) hreg))
    · exact hf.2.1.trans ((congrArg (fun pc => pc+8#64) ht.2.2.1).trans (by rw [BitVec.add_assoc]; rfl))
    · intro j hj
      exact (congrArg (fun f : VRegFile => f.read j) hf.2.2.2.1).trans (scalar64_body_live s j hj hw hx)
    · intro p hp'
      have h1 := congrArg (fun m : Arm64.Memory => m.read8 p) hf.2.2.2.2
      exact h1.trans ((scalar64_other_byte t p (by rw [hreg]; exact hp')).trans (congrArg (fun m => m.read8 p) hmem))
  exact Eq.mpr (congrArg (fun v => BlockFrame s v 12 10 11 4 12 48 (s.regs.read 11+(-8#64))) (exec_append scalar64Body scalar64Store s)) hu

theorem scalar32_store_frame (s : Arm64.State) (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 4 = true) (h1 : s.mem.canWrite (s.regs.read 11+(-8#64)+4#64) 4 = true) (h2 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    let t := execWords scalar32Store s
    t.regs = s.regs.write 11 (s.regs.read 11+12#64) ∧ t.pc = s.pc+8#64 ∧
    t.status = s.status ∧ t.vregs = s.vregs ∧ t.mem = stored32 s := by
  rw [scalar32_store_effect s h0 h1 h2]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The scalar FP64 block's actual writes preserve memory permissions. -/
theorem scalar64_block_mono (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true)
    (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords scalar64Block s).mem := by
  let t := execWords scalar64Body s
  have H := scalar64_body_frame s hw hx
  have R : t.regs.read 11=s.regs.read 11 := by rw [H.2.1]; rfl
  have p0 : t.mem.canWrite (t.regs.read 11+(-8#64)) 8 = true := by rw [H.1,R]; exact h0
  have p1 : t.mem.canWrite (t.regs.read 11) 4 = true := by rw [H.1,R]; exact h1
  have F := scalar64_store_frame t p0 p1
  have A := NoCompiler.ISA.AArch64.Typed.memMono_writeSized t.mem .X64
    (t.regs.read 11+(-8#64)) (t.readVReg64 4)
  have B := NoCompiler.ISA.AArch64.Typed.memMono_writeSized
    (t.mem.writeSized .X64 (t.regs.read 11+(-8#64)) (t.readVReg64 4)) .W32
    (t.regs.read 11) ((t.readVReg32 3).zeroExtend 64)
  have M : NoCompiler.ISA.AArch64.Typed.MemMono t.mem (stored64 t) := by
    simpa [stored64,Memory.writeSized] using A.trans B
  rw [show scalar64Block=scalar64Body++scalar64Store by decide,exec_append]
  change NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords scalar64Store t).mem
  rw [F.2.2.2.2,← H.1]
  exact M

theorem scalar32_block_frame (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 4 = true) (hx : s.mem.canRead (s.regs.read 8) 4 = true)
    (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 4 = true) (h1 : s.mem.canWrite (s.regs.read 11+(-8#64)+4#64) 4 = true) (h2 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    BlockFrame s (execWords scalar32Block s) 10 8 11 4 12 32 (s.regs.read 11+(-8#64)) := by
  let t := execWords scalar32Body s
  let u := execWords scalar32Store t
  have ht := scalar32_body_frame s hw hx
  have hregs : t.regs = (s.regs.write 10 (s.regs.read 10+4#64)).write 8 (s.regs.read 8+4#64) := ht.2.1
  have hreg : t.regs.read 11 = s.regs.read 11 := (congrArg (fun f : RegFile => f.read 11) hregs).trans (by rfl)
  have hmem : t.mem = s.mem := ht.1
  have p0 : t.mem.canWrite (t.regs.read 11+(-8#64)) 4 = true := by rw [hmem,hreg]; exact h0
  have p1 : t.mem.canWrite (t.regs.read 11+(-8#64)+4#64) 4 = true := by rw [hmem,hreg]; exact h1
  have p2 : t.mem.canWrite (t.regs.read 11) 4 = true := by rw [hmem,hreg]; exact h2
  have hf := scalar32_store_frame t p0 p1 p2
  have hu : BlockFrame s u 10 8 11 4 12 32 (s.regs.read 11+(-8#64)) := by
    refine ⟨?_, ?_, hf.2.2.1.trans ht.2.2.2, ?_, ?_⟩
    · exact hf.1.trans ((congrArg (fun f => f.write 11 (t.regs.read 11+12#64)) hregs).trans
        (congrArg (fun v => ((s.regs.write 10 (s.regs.read 10+4#64)).write 8 (s.regs.read 8+4#64)).write 11 (v+12#64)) hreg))
    · exact hf.2.1.trans ((congrArg (fun pc => pc+8#64) ht.2.2.1).trans (by rw [BitVec.add_assoc]; rfl))
    · intro j hj
      exact (congrArg (fun f : VRegFile => f.read j) hf.2.2.2.1).trans (scalar32_body_live s j hj hw hx)
    · intro p hp'
      have h1 := congrArg (fun m : Arm64.Memory => m.read8 p) hf.2.2.2.2
      exact h1.trans ((scalar32_other_byte t p (by rw [hreg]; exact hp')).trans (congrArg (fun m => m.read8 p) hmem))
  exact Eq.mpr (congrArg (fun v => BlockFrame s v 10 8 11 4 12 32 (s.regs.read 11+(-8#64))) (exec_append scalar32Body scalar32Store s)) hu


/-- The decoded SUBS counter instruction and B.NE branch. -/
def countedResult (s : Arm64.State) (r : BitVec 5) (delta offset : BitVec 64) : Arm64.State :=
  let flags := (AddWithCarry64 (s.regs.read r) (~~~delta) true).2
  let pc := if s.regs.read r = delta then s.pc+8#64 else s.pc+4#64+offset
  ((s.writeReg64 (.gpr r) (s.regs.read r-delta)).setPState flags).setPC pc

private theorem subs_general (s : Arm64.State) (r : BitVec 5) (d : BitVec 12) (hr : (r==31#5)=false) :
    exec (.addSubImm .W64 .SUBS (.gpr r) (.gpr r) d false) s =
      ((s.writeReg64 (.gpr r) (s.regs.read r-(d.zeroExtend 64))).setPState
        (AddWithCarry64 (s.regs.read r) (~~~(d.zeroExtend 64)) true).2).advancePC := by
  simp only [exec, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64, hr,
    Bool.false_eq_true, ite_false, ite_true, State.writeReg, awc64_sub]

private theorem branch_ne (s : Arm64.State) (offset : BitVec 64) :
    exec (.bCond .NE offset) s = if s.pstate.z = false then s.setPC (s.pc+offset) else s.advancePC := by
  change (if !s.pstate.z then s.setPC (s.pc+offset) else s.advancePC) = _
  cases s.pstate.z <;> rfl

private theorem subs_zero (a d : BitVec 64) : (AddWithCarry64 a (~~~d) true).2.z = (a == d) := by
  change ((AddWithCarry64 a (~~~d) true).1 == 0#64) = _
  rw [awc64_sub]
  bv_decide

theorem counted_effect (s : Arm64.State) (r : BitVec 5) (d : BitVec 12) (offset : BitVec 64)
    (hr : (r==31#5)=false) :
    exec (.bCond .NE offset) (exec (.addSubImm .W64 .SUBS (.gpr r) (.gpr r) d false) s) =
      countedResult s r (d.zeroExtend 64) offset := by
  rw [subs_general _ _ _ hr, branch_ne]
  unfold countedResult
  simp only [State.advancePC, State.setPState, State.writeReg64, subs_zero]
  by_cases h : s.regs.read r = d.zeroExtend 64 <;> simp [h, State.setPC, BitVec.add_assoc]

def vector64Control : List (BitVec 32) := [0xf10011ad, 0x54fffd41]

theorem vector64_control_effect (s : Arm64.State) :
    execWords vector64Control s = countedResult s 13 4 (-88#64) := by
  change exec (.bCond .NE (-88#64)) (exec (.addSubImm .W64 .SUBS (.gpr 13) (.gpr 13) 4 false) s) = _
  exact counted_effect s 13 4 (-88#64) (by decide)

def vector32Control : List (BitVec 32) := [0xf10011ad, 0x54ffff01]

theorem vector32_control_effect (s : Arm64.State) :
    execWords vector32Control s = countedResult s 13 4 (-32#64) := by
  change exec (.bCond .NE (-32#64)) (exec (.addSubImm .W64 .SUBS (.gpr 13) (.gpr 13) 4 false) s) = _
  exact counted_effect s 13 4 (-32#64) (by decide)

def scalar64Control : List (BitVec 32) := [0xf1000508, 0x54fffe61]

theorem scalar64_control_effect (s : Arm64.State) :
    execWords scalar64Control s = countedResult s 8 1 (-52#64) := by
  change exec (.bCond .NE (-52#64)) (exec (.addSubImm .W64 .SUBS (.gpr 8) (.gpr 8) 1 false) s) = _
  exact counted_effect s 8 1 (-52#64) (by decide)

def scalar32Control : List (BitVec 32) := [0xf1000529, 0x54fffee1]

theorem scalar32_control_effect (s : Arm64.State) :
    execWords scalar32Control s = countedResult s 9 1 (-36#64) := by
  change exec (.bCond .NE (-36#64)) (exec (.addSubImm .W64 .SUBS (.gpr 9) (.gpr 9) 1 false) s) = _
  exact counted_effect s 9 1 (-36#64) (by decide)

/-- One complete body/branch iteration, with modular pointer updates and
only the indicated output byte interval changed. -/
structure StepFrame (s t : Arm64.State) (wreg xreg outreg countreg : BitVec 5)
    (inputBytes outputBytes delta : BitVec 64) (outputBase head exit : BitVec 64) : Prop where
  regs : t.regs = (((s.regs.write wreg (s.regs.read wreg+inputBytes)).write xreg
    (s.regs.read xreg+inputBytes)).write outreg (s.regs.read outreg+outputBytes)).write countreg (s.regs.read countreg-delta)
  pc : t.pc = if s.regs.read countreg = delta then exit else head
  status : t.status = s.status
  live : ∀ j : BitVec 5, (j=0 ∨ j=1 ∨ j=2) → t.readVReg128 j = s.readVReg128 j
  other : ∀ p, outputBytes.toNat ≤ (p-outputBase).toNat → t.mem.read8 p = s.mem.read8 p

private theorem finish_counted (s t : Arm64.State) (wreg xreg outreg countreg : BitVec 5)
    (inputBytes outputBytes pcBytes delta off outputBase head exit : BitVec 64)
    (hn : (countreg == 31#5) = false) (hd : countreg ≠ wreg ∧ countreg ≠ xreg ∧ countreg ≠ outreg)
    (hpc : s.pc+pcBytes+4#64+off = head) (hexit : s.pc+pcBytes+8#64 = exit)
    (h : BlockFrame s t wreg xreg outreg inputBytes outputBytes pcBytes outputBase) :
    StepFrame s (countedResult t countreg delta off) wreg xreg outreg countreg inputBytes outputBytes delta outputBase head exit := by
  have hr : t.regs.read countreg = s.regs.read countreg := by
    rw [h.regs, store_reg_read, ite_eq_right hd.2.2, store_reg_read, ite_eq_right hd.2.1, store_reg_read, ite_eq_right hd.1]
  refine ⟨?_, ?_, h.status, ?_, ?_⟩
  · unfold countedResult
    simp only [State.setPC, State.setPState, State.writeReg64, hn, Bool.false_eq_true, ite_false]
    rw [hr,h.regs]
  · unfold countedResult
    change (if t.regs.read countreg = delta then t.pc+8#64 else t.pc+4#64+off) = _
    rw [hr,h.pc, hpc, hexit]
  · exact h.live
  · exact h.other

def vector64Iteration := vector64Block ++ vector64Control

theorem vector64_iteration_frame (s : Arm64.State) (hpc : s.pc = 0x105cc#64)
    (h : BlockFrame s (execWords vector64Block s) 10 11 12 16 48 84 (s.regs.read 12)) :
    StepFrame s (execWords vector64Iteration s) 10 11 12 13 16 48 4 (s.regs.read 12) 0x105cc 0x10628 := by
  unfold vector64Iteration
  rw [exec_append, vector64_control_effect]
  exact finish_counted s (execWords vector64Block s) 10 11 12 13 16 48 84 4 (-88#64) (s.regs.read 12) 0x105cc 0x10628 (by decide) (by decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide) h

def vector32Iteration := vector32Block ++ vector32Control

theorem vector32_iteration_frame (s : Arm64.State) (hpc : s.pc = 0x106c4#64)
    (h : BlockFrame s (execWords vector32Block s) 10 11 12 16 48 28 (s.regs.read 12)) :
    StepFrame s (execWords vector32Iteration s) 10 11 12 13 16 48 4 (s.regs.read 12) 0x106c4 0x106e8 := by
  unfold vector32Iteration
  rw [exec_append, vector32_control_effect]
  exact finish_counted s (execWords vector32Block s) 10 11 12 13 16 48 28 4 (-32#64) (s.regs.read 12) 0x106c4 0x106e8 (by decide) (by decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide) h

def scalar64Iteration := scalar64Block ++ scalar64Control

theorem scalar64_iteration_frame (s : Arm64.State) (hpc : s.pc = 0x1064c#64)
    (h : BlockFrame s (execWords scalar64Block s) 12 10 11 4 12 48 (s.regs.read 11+(-8#64))) :
    StepFrame s (execWords scalar64Iteration s) 12 10 11 8 4 12 1 (s.regs.read 11+(-8#64)) 0x1064c 0x10684 := by
  unfold scalar64Iteration
  rw [exec_append, scalar64_control_effect]
  exact finish_counted s (execWords scalar64Block s) 12 10 11 8 4 12 48 1 (-52#64) (s.regs.read 11+(-8#64)) 0x1064c 0x10684 (by decide) (by decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide) h

theorem vector64_iteration_mono (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 10) 16 = true) (hx : s.mem.canRead (s.regs.read 11) 16 = true)
    (ho : s.mem.canWrite (s.regs.read 12) 48 = true) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords vector64Iteration s).mem := by
  rw [vector64Iteration,exec_append,vector64_control_effect]
  exact vector64_block_mono s hw hx ho

theorem scalar64_iteration_mono (s : Arm64.State)
    (hw : s.mem.canRead (s.regs.read 12) 4 = true) (hx : s.mem.canRead (s.regs.read 10) 4 = true)
    (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords scalar64Iteration s).mem := by
  rw [scalar64Iteration,exec_append,scalar64_control_effect]
  exact scalar64_block_mono s hw hx h0 h1

def scalar32Iteration := scalar32Block ++ scalar32Control

theorem scalar32_iteration_frame (s : Arm64.State) (hpc : s.pc = 0x1070c#64)
    (h : BlockFrame s (execWords scalar32Block s) 10 8 11 4 12 32 (s.regs.read 11+(-8#64))) :
    StepFrame s (execWords scalar32Iteration s) 10 8 11 9 4 12 1 (s.regs.read 11+(-8#64)) 0x1070c 0x10734 := by
  unfold scalar32Iteration
  rw [exec_append, scalar32_control_effect]
  exact finish_counted s (execWords scalar32Block s) 10 8 11 9 4 12 32 1 (-36#64) (s.regs.read 11+(-8#64)) 0x1070c 0x10734 (by decide) (by decide)
    (by rw [hpc]; decide) (by rw [hpc]; decide) h

theorem vector_iteration_near (l r : Arm64.State) (h : VectorContract l r) :
    ∀ i < 4, ∀ c < 3,
      Near ((execWords vector64Iteration l).mem.read32 (l.regs.read 12 + BitVec.ofNat 64 (12*i+4*c)))
        ((execWords vector32Iteration r).mem.read32 (r.regs.read 12 + BitVec.ofNat 64 (12*i+4*c))) := by
  intro i hi c hc
  unfold vector64Iteration vector32Iteration
  rw [exec_append, exec_append, vector64_control_effect, vector32_control_effect]
  exact vector_block_near l r h i hi c hc

theorem scalar_iteration_near (l r : Arm64.State) (h : ScalarContract l r) :
    ∀ c < 3, Near ((execWords scalar64Iteration l).mem.read32 (l.regs.read 11+(-8#64)+BitVec.ofNat 64 (4*c)))
      ((execWords scalar32Iteration r).mem.read32 (r.regs.read 11+(-8#64)+BitVec.ofNat 64 (4*c))) := by
  intro c hc
  unfold scalar64Iteration scalar32Iteration
  rw [exec_append, exec_append, scalar64_control_effect, scalar32_control_effect]
  exact scalar_block_near l r h c hc

private theorem counted_simd_frame (s : Arm64.State) (r : BitVec 5) (delta offset : BitVec 64) :
    (countedResult s r delta offset).vregs=s.vregs := by
  unfold countedResult
  split <;> rfl

theorem vector64_iteration_fallback_live (s : Arm64.State) (j : BitVec 5) (hj : j=13 ∨ j=14)
    (hw : s.mem.canRead (s.regs.read 10) 16=true) (hx : s.mem.canRead (s.regs.read 11) 16=true)
    (ho : s.mem.canWrite (s.regs.read 12) 48=true) :
    (execWords vector64Iteration s).readVReg128 j=s.readVReg128 j := by
  let t := execWords vector64Body s
  have ht := vector64_body_frame s hw hx
  have hreg : t.regs.read 12=s.regs.read 12 :=
    (congrArg (fun f : RegFile => f.read 12) ht.2.1).trans (by rfl)
  have hp : t.mem.canWrite (t.regs.read 12) 48=true := by rw [ht.1,hreg]; exact ho
  have hf := vector_store_frame t hp
  rw [vector64Iteration,exec_append,vector64_control_effect]
  have C := counted_simd_frame (execWords vector64Block s) 13 4 (-88#64)
  change (countedResult (execWords vector64Block s) 13 4 (-88#64)).vregs.read j=_
  rw [C]
  change (execWords vector64Block s).readVReg128 j=_
  rw [show vector64Block=vector64Body ++ [0x4c9f4985] by decide,exec_append]
  exact (congrArg (fun f : VRegFile => f.read j) hf.2.2.2.1).trans
    (vector64_body_live_with_fallback s j (by rcases hj with h|h <;> simp [h]) hw hx)

theorem scalar64_iteration_fallback_live (s : Arm64.State) (j : BitVec 5) (hj : j=13 ∨ j=14)
    (hw : s.mem.canRead (s.regs.read 12) 4=true) (hx : s.mem.canRead (s.regs.read 10) 4=true)
    (h0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8=true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4=true) :
    (execWords scalar64Iteration s).readVReg128 j=s.readVReg128 j := by
  let t := execWords scalar64Body s
  have ht := scalar64_body_frame s hw hx
  have hreg : t.regs.read 11=s.regs.read 11 :=
    (congrArg (fun f : RegFile => f.read 11) ht.2.1).trans (by rfl)
  have p0 : t.mem.canWrite (t.regs.read 11+(-8#64)) 8=true := by rw [ht.1,hreg]; exact h0
  have p1 : t.mem.canWrite (t.regs.read 11) 4=true := by rw [ht.1,hreg]; exact h1
  have hf := scalar64_store_frame t p0 p1
  rw [scalar64Iteration,exec_append,scalar64_control_effect]
  have C := counted_simd_frame (execWords scalar64Block s) 8 1 (-52#64)
  change (countedResult (execWords scalar64Block s) 8 1 (-52#64)).vregs.read j=_
  rw [C]
  change (execWords scalar64Block s).readVReg128 j=_
  rw [show scalar64Block=scalar64Body ++ scalar64Store by decide,exec_append]
  exact (congrArg (fun f : VRegFile => f.read j) hf.2.2.2.1).trans
    (scalar64_body_live_with_fallback s j (by rcases hj with h|h <;> simp [h]) hw hx)

end StereoApprox.Row
