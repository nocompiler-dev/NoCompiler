import CanonicalScalar
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Store
import CanonicalMinimum
import RowScalarStore
import Std.Tactic.BVDecide

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP NoCompiler.Rel.Approx StereoApprox.Row
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

/-- The floating comparison used by the scalar loop is ordered greater-than
on non-NaN inputs; HI would include unordered on arbitrary inputs. -/
theorem cmp_hi_is_gt (a b : BitVec 64) (ha : fpIsNaN fpFormat64 a = false) (hb : fpIsNaN fpFormat64 b = false) :
    ConditionHolds .HI (fpCmp fpFormat64 false a b).1 = fpLt fpFormat64 b a := by
  unfold fpCmp ConditionHolds
  simp only [ha,hb,Bool.false_or,Bool.false_eq_true,ite_false]
  unfold fpEq fpLt
  simp only [ha,hb,Bool.not_false,Bool.true_and]
  unfold fpIsZero fpAbs
  unfold fpFormat64 FpFormat.width at *
  dsimp at *
  bv_decide

def minimumCompareWords := (standardScalarWords.drop 31).take 4

private theorem fabd_effect (s : Arm64.State) : execWords [0x7ef9d75a] s =
    ((s.writeVReg64 26 (fpAbsDiff fpFormat64 (s.readVReg64 26) (s.readVReg64 25)).1).orFpsr
      (fpAbsDiff fpFormat64 (s.readVReg64 26) (s.readVReg64 25)).2).advancePC := rfl

private theorem move_epsilon (s : Arm64.State) : execWords [0x9e67021e] s =
    (s.writeVReg64 30 (s.regs.read 16)).advancePC := rfl

private theorem narrow_y (s : Arm64.State) : execWords [0x1e6243bd] s =
    ((s.writeVReg32 29 (evalFpCvt64To32 (s.readVReg64 29))).orFpsr
      (evalFpCvt64To32Flags (s.readVReg64 29))).advancePC := rfl

private theorem compare_effect (s : Arm64.State) : execWords [0x1e7e2340] s =
    ((s.setPState (evalFpCmp64 false (s.readVReg64 26) (s.readVReg64 30))).orFpsr
      (evalFpCmpFlags64 false (s.readVReg64 26) (s.readVReg64 30))).advancePC := rfl

/-- FABD, epsilon move, Y narrowing and FCMP from the measured scalar loop. -/
theorem scalar_compare (s : Arm64.State) :
    let t := execWords minimumCompareWords s
    t.readVReg32 28 = s.readVReg32 28 ∧
    t.readVReg32 29 = evalFpCvt64To32 (s.readVReg64 29) ∧
    t.readVReg32 27 = s.readVReg32 27 ∧
    t.pstate = (fpCmp fpFormat64 false (fpAbsDiff fpFormat64 (s.readVReg64 26) (s.readVReg64 25)).1 (s.regs.read 16)).1 ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc+16#64 := by
  dsimp only
  rw [show minimumCompareWords = [0x7ef9d75a,0x9e67021e,0x1e6243bd,0x1e7e2340] by decide,
    exec_cons,fabd_effect,exec_cons,move_epsilon,exec_cons,narrow_y,compare_effect]
  refine ⟨rfl,?_,rfl,?_,rfl,rfl,rfl,?_⟩
  · change ((evalFpCvt64To32 (s.readVReg64 29)).zeroExtend 128).truncate 32 = _
    simp <;> try rfl
  · change (fpCmp fpFormat64 false
      (((fpAbsDiff fpFormat64 (s.readVReg64 26) (s.readVReg64 25)).1.zeroExtend 128).truncate 64)
      (((s.regs.read 16).zeroExtend 128).truncate 64)).1 = _
    simp <;> try rfl

  · change s.pc+4#64+4#64+4#64+4#64 = _; bv_omega

/-- The measured compare takes the keep-depth edge exactly when the grid
minimum predicate says so. This also proves the compare input is finite. -/
theorem scalar_compare_grid (s : Arm64.State) (d m : Fin 65536)
    (hd : s.readVReg64 26 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val)))
    (hm : s.readVReg64 25 = evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val)))
    (he : s.regs.read 16 = epsilon64) :
    ConditionHolds .HI (execWords minimumCompareWords s).pstate = decide (d ≠ m) := by
  rw [(scalar_compare s).2.2.2.1,hd,hm,he]
  let a := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 d.val))
  let b := evalFpCvt32To64 (disparity32 (BitVec.ofNat 16 m.val))
  have ha := disparity_grid d
  have hb := disparity_grid m
  have hval : fpVal fpFormat64 epsilon64 = some (1/8388608) := by decide +kernel
  -- The absolute difference stays finite for every pair of signed shorts.
  have hbound : (((BitVec.ofNat 16 d.val).toInt : Rat)/16-((BitVec.ofNat 16 m.val).toInt : Rat)/16).abs ≤ maxFin fpFormat64 := by
    have ha0 : -32768 ≤ (BitVec.ofNat 16 d.val).toInt := BitVec.le_toInt _
    have ha1 : (BitVec.ofNat 16 d.val).toInt ≤ 32767 := BitVec.toInt_le
    have hb0 : -32768 ≤ (BitVec.ofNat 16 m.val).toInt := BitVec.le_toInt _
    have hb1 : (BitVec.ofNat 16 m.val).toInt ≤ 32767 := BitVec.toInt_le
    have A := Rat.intCast_le_intCast.mpr ha0
    have A' := Rat.intCast_le_intCast.mpr ha1
    have B := Rat.intCast_le_intCast.mpr hb0
    have B' := Rat.intCast_le_intCast.mpr hb1
    have h : (((BitVec.ofNat 16 d.val).toInt : Rat)/16-((BitVec.ofNat 16 m.val).toInt : Rat)/16).abs ≤ 4096 := by
      rw [abs_le_iff]; constructor <;> grind
    exact Rat.le_trans h (by decide +kernel)
  obtain ⟨r,hr,_⟩ := fpSub_near fpFormat64 (NoCompiler.Rel.Approx.fmtOf_ok true) _ _ ha hb hbound
  have hf : fpVal fpFormat64 (fpAbsDiff fpFormat64 a b).1 = some r.abs := by
    unfold fpAbsDiff
    rw [fpVal_abs]
    change (fpVal fpFormat64 (fpSub fpFormat64 .RNE a b).1).map Rat.abs = _
    change fpVal fpFormat64 (fpSub fpFormat64 .RNE a b).1 = some r at hr
    rw [hr]; rfl
  rw [cmp_hi_is_gt _ _ (fpIsNaN_false _ _ hf) (fpIsNaN_false _ _ hval)]
  exact grid_minimum_guard d m

def standardScalarStoreWords := (standardScalarWords.drop 35).take 4

def scalarOutBase (s : Arm64.State) := s.regs.read 11 + (-4#64)

def selectedDepth (s : Arm64.State) : BitVec 32 :=
  if ConditionHolds .HI s.pstate then s.readVReg32 27 else (s.regs.read 17).truncate 32

def standardStored (s : Arm64.State) : Arm64.Memory :=
  ((s.mem.write32 (scalarOutBase s) (s.readVReg32 28)).write32 (s.regs.read 11) (s.readVReg32 29)).write32
    (s.regs.read 11+4#64) (selectedDepth s)

private theorem pair_store (s : Arm64.State) (h0 : s.mem.canWrite (scalarOutBase s) 4 = true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4 = true) :
    execWords [0x2d3ff57c] s = (s.setMem ((s.mem.write32 (scalarOutBase s) (s.readVReg32 28)).write32
      (s.regs.read 11) (s.readVReg32 29))).advancePC := by
  have he : scalarOutBase s+4#64 = s.regs.read 11 := by unfold scalarOutBase; bv_omega
  change (if !(s.mem.canWrite (scalarOutBase s) 4 && s.mem.canWrite (scalarOutBase s+4#64) 4) then
    s.setStatus (.Exception "permission fault") else
    (s.setMem ((s.mem.write32 (scalarOutBase s) (s.readVReg32 28)).write32
      (scalarOutBase s+4#64) (s.readVReg32 29))).advancePC) = _
  rw [he]
  simp only [h0,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem load_bigZ (s : Arm64.State) : execWords [0x1e27023a] s =
    (s.writeVReg32 26 ((s.regs.read 17).truncate 32)).advancePC := rfl

private theorem select_depth (s : Arm64.State) : execWords [0x1e3a8f7a] s =
    (s.writeVReg32 26 (if ConditionHolds .HI s.pstate then s.readVReg32 27 else s.readVReg32 26)).advancePC := rfl

private theorem store_depth (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 11+4#64) 4 = true) :
    execWords [0xbd00057a] s = (s.setMem (s.mem.write32 (s.regs.read 11+4#64) (s.readVReg32 26))).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 11+4#64) 4) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write32 (s.regs.read 11+4#64) (s.readVReg32 26))).advancePC) = _
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]

/-- The reference pair store precedes the Z selection and final depth store. -/
def standardPairStored (s : State) : Memory :=
  (s.mem.write32 (scalarOutBase s) (s.readVReg32 28)).write32 (s.regs.read 11) (s.readVReg32 29)

theorem standard_pair_prefix_frame (s : State)
    (h0 : s.mem.canWrite (scalarOutBase s) 4=true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4=true) (j : Fin 3) :
    let t := execWords (standardScalarStoreWords.take (j.val+1)) s
    t.mem=standardPairStored s ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*(j.val+1)) := by
  have E := pair_store s h0 h1
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases J with J|J|J
  all_goals dsimp only; rw [J]
  · rw [show standardScalarStoreWords.take (0+1)=[0x2d3ff57c] by decide,E]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show standardScalarStoreWords.take (1+1)=[0x2d3ff57c,0x1e27023a] by decide,exec_cons,E]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show standardScalarStoreWords.take (2+1)=[0x2d3ff57c,0x1e27023a,0x1e3a8f7a] by decide,exec_cons,E]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

theorem standard_pair_stored_mono (s : State) : Typed.MemMono s.mem (standardPairStored s) := by
  let a := s.mem.writeSized .W32 (scalarOutBase s) ((s.readVReg32 28).zeroExtend 64)
  have A := Typed.memMono_writeSized s.mem .W32 (scalarOutBase s) ((s.readVReg32 28).zeroExtend 64)
  have B := Typed.memMono_writeSized a .W32 (s.regs.read 11) ((s.readVReg32 29).zeroExtend 64)
  simpa [a,standardPairStored,Memory.writeSized] using A.trans B

open NoCompiler NoCompiler.ISA.AArch64.Rel in
theorem standard_pair_stored_other (s : State) (p : BitVec 64)
    (h : 12≤(p-scalarOutBase s).toNat) : (standardPairStored s).read8 p=s.mem.read8 p := by
  have view32 (m : Memory) (a : BitVec 64) (v : BitVec 32) :
      view (m.write32 a v)=writeLE (view m) a v.toNat 4 := by
    have H := view_writeSized m .W32 a (v.zeroExtend 64)
    simpa [Memory.writeSized,Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2^32<2^64))] using H
  have E : view (standardPairStored s)=writeLE (writeLE (view s.mem) (scalarOutBase s) (s.readVReg32 28).toNat 4)
      (s.regs.read 11) (s.readVReg32 29).toNat 4 := by unfold standardPairStored; rw [view32,view32]
  have H := congrFun E p
  change (standardPairStored s).read8 p=_ at H
  rw [H,Machine.Bytes.writeLE_apply _ _ _ (by decide)]
  have F : 4≤(p-s.regs.read 11).toNat := by
    have K : p-s.regs.read 11=(p-scalarOutBase s)-4#64 := by unfold scalarOutBase; bv_omega
    rw [K,BitVec.toNat_sub,show (4#64).toNat=4 by decide]
    have := (p-scalarOutBase s).isLt
    omega
  rw [ite_eq_right (by omega),Machine.Bytes.writeLE_apply _ _ _ (by decide),ite_eq_right (by omega)]
  rfl

/-- Measured STP, MOV, FCSEL and STR, including exact Z sentinel and output
addresses. The third store has the same permissions after the first two. -/
theorem standard_scalar_store_effect (s : Arm64.State)
    (h0 : s.mem.canWrite (scalarOutBase s) 4 = true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4 = true)
    (h2 : s.mem.canWrite (s.regs.read 11+4#64) 4 = true) :
    let t := execWords standardScalarStoreWords s
    t.mem = standardStored s ∧ t.regs = s.regs ∧ t.status = s.status ∧ t.pc = s.pc+16#64 := by
  dsimp only
  rw [show standardScalarStoreWords = [0x2d3ff57c,0x1e27023a,0x1e3a8f7a,0xbd00057a] by decide,
    exec_cons,pair_store s h0 h1,exec_cons,load_bigZ,exec_cons,select_depth,store_depth]
  · refine ⟨?_,rfl,rfl,?_⟩
    · unfold standardStored selectedDepth
      simp (config := {decide := true}) only [State.setMem,State.advancePC,State.writeVReg32,State.writeVReg128,State.readVReg32,State.readVReg128,
      VRegFile.write,VRegFile.read,ite_true,ite_false]
      by_cases h : ConditionHolds .HI s.pstate = true <;> simp [h]
    · change s.pc+4#64+4#64+4#64+4#64 = _; bv_omega
  · change ((s.mem.write32 (scalarOutBase s) (s.readVReg32 28)).write32 (s.regs.read 11) (s.readVReg32 29)).canWrite
      (s.regs.read 11+4#64) 4 = true
    have h32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) : (m.write32 a v).canWrite p 4 = m.canWrite p 4 := by
      simpa [Memory.writeSized] using NoCompiler.ISA.AArch64.Lowering.canWrite_after_store m .W32 a (v.zeroExtend 64) p 4
    rw [h32,h32]; exact h2

/-- All three reference output stores preserve mapped read/write permissions. -/
theorem scalar_compare_live (s : Arm64.State) (r : BitVec 5)
    (h26 : r≠26) (h29 : r≠29) (h30 : r≠30) :
    (execWords minimumCompareWords s).readVReg64 r=s.readVReg64 r := by
  rw [show minimumCompareWords = [0x7ef9d75a,0x9e67021e,0x1e6243bd,0x1e7e2340] by decide,
    exec_cons,fabd_effect,exec_cons,move_epsilon,exec_cons,narrow_y,compare_effect]
  change ((if r=29 then _ else if r=30 then _ else if r=26 then _ else s.readVReg128 r).truncate 64)=_
  rw [ite_eq_right h29,ite_eq_right h30,ite_eq_right h26]
  rfl

theorem standard_stored_mono (s : Arm64.State) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (standardStored s) := by
  let a := s.mem.writeSized .W32 (scalarOutBase s) ((s.readVReg32 28).zeroExtend 64)
  let b := a.writeSized .W32 (s.regs.read 11) ((s.readVReg32 29).zeroExtend 64)
  have A := NoCompiler.ISA.AArch64.Typed.memMono_writeSized s.mem .W32
    (scalarOutBase s) ((s.readVReg32 28).zeroExtend 64)
  have B := NoCompiler.ISA.AArch64.Typed.memMono_writeSized a .W32
    (s.regs.read 11) ((s.readVReg32 29).zeroExtend 64)
  have C := NoCompiler.ISA.AArch64.Typed.memMono_writeSized b .W32
    (s.regs.read 11+4#64) ((selectedDepth s).zeroExtend 64)
  simpa [a,b,standardStored,Memory.writeSized] using (A.trans B).trans C

theorem standard_scalar_store_live (s : Arm64.State)
    (h0 : s.mem.canWrite (scalarOutBase s) 4 = true)
    (h1 : s.mem.canWrite (s.regs.read 11) 4 = true)
    (h2 : s.mem.canWrite (s.regs.read 11+4#64) 4 = true) :
    ∀ r : BitVec 5, r≠26 → (execWords standardScalarStoreWords s).readVReg64 r=s.readVReg64 r := by
  have H := NoCompiler.ISA.AArch64.Lowering.canWrite_after_store s.mem .W32
    (scalarOutBase s) ((s.readVReg32 28).zeroExtend 64) (s.regs.read 11+4#64) 4
  have J := NoCompiler.ISA.AArch64.Lowering.canWrite_after_store
    (s.mem.writeSized .W32 (scalarOutBase s) ((s.readVReg32 28).zeroExtend 64)) .W32
    (s.regs.read 11) ((s.readVReg32 29).zeroExtend 64) (s.regs.read 11+4#64) 4
  have K : ((s.mem.write32 (scalarOutBase s) (s.readVReg32 28)).write32
      (s.regs.read 11) (s.readVReg32 29)).canWrite (s.regs.read 11+4#64) 4=true := by
    simpa [Memory.writeSized] using (J.trans H).trans h2
  intro r hr
  rw [show standardScalarStoreWords = [0x2d3ff57c,0x1e27023a,0x1e3a8f7a,0xbd00057a] by decide,
    exec_cons,pair_store s h0 h1,exec_cons,load_bigZ,exec_cons,select_depth,store_depth]
  · change ((if r=26 then _ else if r=26 then _ else s.readVReg128 r).truncate 64)=_
    rw [ite_eq_right hr,ite_eq_right hr]; rfl
  · exact K

/-- Reuse the existing interleaved scalar store readback and byte frame
proofs by matching their register roles and output base. -/
def equivalentStoreState (s : Arm64.State) : Arm64.State :=
  (((s.writeReg64 (.gpr 11) (s.regs.read 11+4#64)).writeVReg32 4 (s.readVReg32 28)).writeVReg32 5
    (s.readVReg32 29)).writeVReg32 3 (selectedDepth s)

private theorem equivalent_base (s : Arm64.State) : (equivalentStoreState s).regs.read 11+(-8#64) = scalarOutBase s := by
  change s.regs.read 11+4#64+(-8#64) = _; unfold scalarOutBase; bv_omega

private theorem equivalent_store (s : Arm64.State) : stored32 (equivalentStoreState s) = standardStored s := by
  unfold stored32 standardStored
  rw [equivalent_base]
  change ((s.mem.write32 (scalarOutBase s) _).write32 (scalarOutBase s+4#64) _).write32 (s.regs.read 11+4#64) _ = _
  rw [show scalarOutBase s+4#64 = s.regs.read 11 by unfold scalarOutBase; bv_omega]
  simp [equivalentStoreState,State.writeVReg32,State.writeVReg128,State.readVReg32,State.readVReg128,VRegFile.write,VRegFile.read]

theorem standard_scalar_readback (s : Arm64.State) (c : Nat) (hc : c < 3) :
    (standardStored s).read32 (scalarOutBase s+BitVec.ofNat 64 (4*c)) =
      if c=0 then s.readVReg32 28 else if c=1 then s.readVReg32 29 else selectedDepth s := by
  have H := read_stored32 (equivalentStoreState s) c hc
  rw [equivalent_store,equivalent_base] at H
  have hcase : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hcase with rfl | rfl | rfl <;> simp [equivalentStoreState,State.writeVReg32,State.writeVReg128,State.readVReg32,State.readVReg128,VRegFile.write,VRegFile.read] at H ⊢
  all_goals exact H

theorem standard_scalar_other (s : Arm64.State) (p : BitVec 64) (h : 12 ≤ (p-scalarOutBase s).toNat) :
    (standardStored s).read8 p = s.mem.read8 p := by
  have H := scalar32_other_byte (equivalentStoreState s) p
  rw [equivalent_store,equivalent_base] at H
  exact H h

end StereoApprox.Canonical
