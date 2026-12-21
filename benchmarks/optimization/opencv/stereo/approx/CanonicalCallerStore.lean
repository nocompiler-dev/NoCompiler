import CanonicalCallerFallback

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def fallbackStoreWords := callerFallbackWords.drop 13

def fallbackOutBase (s : Arm64.State) := s.regs.read 9 + (-8#64)

def fallbackSelectedZ (s : Arm64.State) : BitVec 32 :=
  if fpEq64 (s.readVReg64 0) (s.readVReg64 2)
  then (s.regs.read 25).truncate 32 else s.readVReg32 3

def fallbackStored (s : Arm64.State) : Arm64.Memory :=
  (s.mem.write64 (fallbackOutBase s) (s.readVReg64 4)).write32
    (s.regs.read 9) (fallbackSelectedZ s)

private theorem compare_minimum (s : Arm64.State) : execWords [0x1e622000] s =
    ((s.setPState (evalFpCmp64 false (s.readVReg64 0) (s.readVReg64 2))).orFpsr
      (evalFpCmpFlags64 false (s.readVReg64 0) (s.readVReg64 2))).advancePC := rfl

private theorem compare_eq (a b : BitVec 64) : (evalFpCmp64 false a b).z = fpEq64 a b := by
  unfold evalFpCmp64 fpCmp fpEq64
  by_cases h : fpIsNaN fpFormat64 a || fpIsNaN fpFormat64 b
  · cases ha : fpIsNaN fpFormat64 a <;> cases hb : fpIsNaN fpFormat64 b <;> simp [ha,hb,fpEq] at h ⊢
  · simp only [h,Bool.false_eq_true,ite_false]
    cases he : fpEq fpFormat64 a b <;> cases hl : fpLt fpFormat64 a b <;> simp [*]

private theorem store_pair (s : Arm64.State) (h : s.mem.canWrite (fallbackOutBase s) 8 = true) :
    execWords [0xfc1f8124] s =
      (s.setMem (s.mem.write64 (fallbackOutBase s) (s.readVReg64 4))).advancePC := by
  change (if !(s.mem.canWrite (fallbackOutBase s) 8) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write64 (fallbackOutBase s) (s.readVReg64 4))).advancePC) = _
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem load_sentinel (s : Arm64.State) : execWords [0x1e270322] s =
    (s.writeVReg32 2 ((s.regs.read 25).truncate 32)).advancePC := rfl

private theorem choose_z (s : Arm64.State) : execWords [0x1e230c42] s =
    (s.writeVReg32 2 (if s.pstate.z then s.readVReg32 2 else s.readVReg32 3)).advancePC := rfl

private theorem store_z (s : Arm64.State) (h : s.mem.canWrite (s.regs.read 9) 4 = true) :
    execWords [0xbd000122] s = (s.setMem (s.mem.write32 (s.regs.read 9) (s.readVReg32 2))).advancePC := by
  change (if !(s.mem.canWrite (s.regs.read 9+0#64) 4) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write32 (s.regs.read 9+0#64) (s.readVReg32 2))).advancePC) = _
  rw [BitVec.add_zero]
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem count_fallback (s : Arm64.State) : execWords [0x91000718] s =
    (s.writeReg64 (.gpr 24) (AddWithCarry64 (s.regs.read 24) 1 false).1).advancePC := rfl

theorem fallback_store_effect_live (s : Arm64.State)
    (h0 : s.mem.canWrite (fallbackOutBase s) 8 = true)
    (h1 : s.mem.canWrite (s.regs.read 9) 4 = true) :
    let t := execWords fallbackStoreWords s
    t.mem = fallbackStored s ∧ t.status = s.status ∧ t.pc = s.pc+24#64 ∧
      (∀ r : BitVec 5, r≠24 → t.regs.read r=s.regs.read r) ∧
      (∀ r : BitVec 5, r≠2 → t.readVReg64 r=s.readVReg64 r) := by
  let a := ((s.setPState (evalFpCmp64 false (s.readVReg64 0) (s.readVReg64 2))).orFpsr
      (evalFpCmpFlags64 false (s.readVReg64 0) (s.readVReg64 2))).advancePC
  let b := (a.writeReg64 (.gpr 24) (AddWithCarry64 (a.regs.read 24) 1 false).1).advancePC
  let c := (b.setMem (b.mem.write64 (fallbackOutBase b) (b.readVReg64 4))).advancePC
  let d := (c.writeVReg32 2 ((c.regs.read 25).truncate 32)).advancePC
  let e := (d.writeVReg32 2 (if d.pstate.z then d.readVReg32 2 else d.readVReg32 3)).advancePC
  have hb : b.mem.canWrite (fallbackOutBase b) 8 = true := h0
  have hm : e.mem = c.mem := rfl
  have hcm : c.mem = b.mem.write64 (fallbackOutBase b) (b.readVReg64 4) := rfl
  have hbm : b.mem = s.mem := rfl
  have hbase : fallbackOutBase b = fallbackOutBase s := rfl
  have hv : b.readVReg64 4 = s.readVReg64 4 := rfl
  have hreg : e.regs.read 9 = s.regs.read 9 := rfl
  have he : e.mem.canWrite (e.regs.read 9) 4 = true := by
    rw [hm,hcm,hbm,hbase,hv,hreg]
    change (s.mem.writeSized .X64 (fallbackOutBase s) (s.readVReg64 4)).canWrite (s.regs.read 9) 4 = true
    rw [NoCompiler.ISA.AArch64.Lowering.canWrite_after_store]
    exact h1
  have E : execWords fallbackStoreWords s =
    (e.setMem (e.mem.write32 (e.regs.read 9) (e.readVReg32 2))).advancePC := by
    rw [show fallbackStoreWords = [0x1e622000,0x91000718,0xfc1f8124,0x1e270322,0x1e230c42,0xbd000122] by decide,
      exec_cons,compare_minimum,exec_cons,count_fallback]
    change execWords [0xfc1f8124,0x1e270322,0x1e230c42,0xbd000122] b = _
    rw [exec_cons,store_pair b hb]
    change execWords [0x1e270322,0x1e230c42,0xbd000122] c = _
    rw [exec_cons,load_sentinel]
    change execWords [0x1e230c42,0xbd000122] d = _
    rw [exec_cons,choose_z]
    exact store_z e he
  dsimp only
  rw [E]
  refine ⟨?_,rfl,?_,?_,?_⟩
  · have H : e.readVReg32 2 = fallbackSelectedZ s := by
      change ((if (evalFpCmp64 false (s.readVReg64 0) (s.readVReg64 2)).z then
        (((s.regs.read 25).truncate 32).zeroExtend 128).truncate 32 else s.readVReg32 3).zeroExtend 128).truncate 32 = _
      rw [compare_eq]
      simp only [fallbackSelectedZ]
      simp
    change e.mem.write32 (e.regs.read 9) (e.readVReg32 2) = _
    rw [hm,hcm,hbm,hbase,hv,hreg,H]
    rfl
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64 = _
    bv_omega
  · intro r hr
    change (if r=24 then _ else s.regs.read r) = _
    rw [ite_eq_right hr]
  · intro r hr
    change ((if r=2 then _ else if r=2 then _ else s.readVReg128 r).truncate 64) = _
    rw [ite_eq_right hr,ite_eq_right hr]
    rfl

theorem fallback_store_effect (s : Arm64.State)
    (h0 : s.mem.canWrite (fallbackOutBase s) 8 = true)
    (h1 : s.mem.canWrite (s.regs.read 9) 4 = true) :
    let t := execWords fallbackStoreWords s
    t.mem = fallbackStored s ∧ t.status = s.status ∧ t.pc = s.pc+24#64 ∧
      (∀ r : BitVec 5, r≠24 → t.regs.read r=s.regs.read r) := by
  have H := fallback_store_effect_live s h0 h1
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩

private def fallbackStoreState (s : Arm64.State) :=
  (s.writeReg64 (.gpr 11) (s.regs.read 9)).writeVReg32 3 (fallbackSelectedZ s)

private theorem fallback_store_match (s : Arm64.State) : stored64 (fallbackStoreState s) = fallbackStored s := by
  unfold stored64 fallbackStoreState fallbackStored fallbackOutBase
  change (s.mem.write64 (s.regs.read 9+(-8#64)) (s.readVReg64 4)).write32
    (s.regs.read 9) (((fallbackSelectedZ s).zeroExtend 128).truncate 32) = _
  simp

theorem fallback_stored_word (s : Arm64.State) (j : Nat) (hj : j<3) :
    (fallbackStored s).read32 (fallbackOutBase s+BitVec.ofNat 64 (4*j)) =
      if j=2 then fallbackSelectedZ s else lane32 (s.readVReg128 4) j := by
  have H := read_stored64 (fallbackStoreState s) j hj
  rw [fallback_store_match] at H
  change (fallbackStored s).read32 (fallbackOutBase s+BitVec.ofNat 64 (4*j)) =
    (if j=2 then ((fallbackSelectedZ s).zeroExtend 128).truncate 32 else lane32 (s.readVReg128 4) j) at H
  simpa using H

theorem fallback_stored_other (s : Arm64.State) (p : BitVec 64)
    (h : 12 ≤ (p-fallbackOutBase s).toNat) : (fallbackStored s).read8 p = s.mem.read8 p := by
  have H := scalar64_other_byte (fallbackStoreState s) p h
  rw [fallback_store_match] at H
  exact H

end StereoApprox.Canonical
