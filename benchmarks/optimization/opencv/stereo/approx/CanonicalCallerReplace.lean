import CanonicalCallerGuard

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

private theorem load_x (s : Arm64.State) (h : s.mem.canRead (s.regs.read 11) 4=true) :
    execWords [0xbd400164] s =
      (s.writeVReg32 4 (s.mem.read32 (s.regs.read 11))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 11+0#64) 4) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg32 4 (s.mem.read32 (s.regs.read 11+0#64))).advancePC) = _
  rw [BitVec.add_zero]
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem fallback_store_results (c : Arm64.State) (x y z : BitVec 32)
    (h0 : c.mem.canWrite (fallbackOutBase c) 8=true)
    (h1 : c.mem.canWrite (c.regs.read 9) 4=true)
    (hx : lane32 (c.readVReg128 4) 0=x)
    (hy : lane32 (c.readVReg128 4) 1=y)
    (hz : fallbackSelectedZ c=z) :
    let t := execWords fallbackStoreWords c
    t.mem.read32 (fallbackOutBase c)=x ∧
    t.mem.read32 (fallbackOutBase c+4#64)=y ∧
    t.mem.read32 (fallbackOutBase c+8#64)=z ∧
    (∀ a, 12 ≤ (a-fallbackOutBase c).toNat → t.mem.read8 a=c.mem.read8 a) := by
  have H := fallback_store_effect c h0 h1
  dsimp only
  rw [H.1]
  have X := fallback_stored_word c 0 (by decide)
  have Y := fallback_stored_word c 1 (by decide)
  have Z := fallback_stored_word c 2 (by decide)
  change (fallbackStored c).read32 (fallbackOutBase c+0#64) = lane32 (c.readVReg128 4) 0 at X
  rw [BitVec.add_zero] at X
  exact ⟨X.trans hx,Y.trans hy,Z.trans hz,fallback_stored_other c⟩

/-- The fallback body starts after the guard has loaded the signed disparity.
The array and constants are the caller's canonical row inputs. -/
structure FallbackHead (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) : Prop where
  d : (s.regs.read 12).truncate 16 = BitVec.ofNat 16 d.val
  cap : s.readVReg64 13=0x3fe4000000000000
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  min : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  y : s.readVReg64 1=evalFpCvt32To64 (axis32 height.val y.val)
  x : s.mem.read32 (s.regs.read 11)=axis32 width.val x.val
  hr : s.mem.canRead (s.regs.read 11) 4=true
  ho0 : s.mem.canWrite (fallbackOutBase s) 8=true
  ho1 : s.mem.canWrite (s.regs.read 9) 4=true

def fallbackResult (width height : Fin 2593) (x y : Fin 2592) (d m : Fin 65536) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  let r := evalFp2Op64 1 0x3ff0000000000000 (fallbackDenominator64 (BitVec.ofNat 16 d.val))
  (evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (axis32 width.val x.val)) r),
    evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 (axis32 height.val y.val)) r),
    if d=m then 0x461c4000 else evalFpCvt64To32 (fpMul64 0x408f400000000000 r))

/-- The arithmetic cut starts at 0x1028ef8 with the real denominator,
the widened Y, and X loaded from the caller's array. -/
structure FallbackArithmeticHead (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) : Prop where
  disp : s.readVReg64 2=signedDisparity64 (BitVec.ofNat 16 d.val)
  denominator : s.readVReg64 3=fallbackDenominator64 (BitVec.ofNat 16 d.val)
  one : s.readVReg64 14=0x3ff0000000000000
  z : s.regs.read 21=0x408f400000000000
  sentinel : (s.regs.read 25).truncate 32=0x461c4000
  min : s.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val)
  y : s.readVReg64 1=evalFpCvt32To64 (axis32 height.val y.val)
  x : s.readVReg32 4=axis32 width.val x.val
  ho0 : s.mem.canWrite (fallbackOutBase s) 8=true
  ho1 : s.mem.canWrite (s.regs.read 9) 4=true

def fallbackOutcome (s t : Arm64.State) (p : BitVec 32 × BitVec 32 × BitVec 32) : Prop :=
  t.mem.read32 (fallbackOutBase s)=p.1 ∧
  t.mem.read32 (fallbackOutBase s+4#64)=p.2.1 ∧
  t.mem.read32 (fallbackOutBase s+8#64)=p.2.2 ∧
  (∀ a, 12 ≤ (a-fallbackOutBase s).toNat → t.mem.read8 a=s.mem.read8 a)

theorem fallback_arith_to_store (b : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackArithmeticHead b width height x y d m) :
    fallbackOutcome b (execWords (fallbackArithmeticWords++fallbackStoreWords) b)
      (fallbackResult width height x y d m) := by
  let c := execWords fallbackArithmeticWords b
  have F := fallback_arithmetic_frame b
  have B := caller_fallback_arithmetic b h.one h.z
  have base : fallbackOutBase c=fallbackOutBase b := by
    unfold fallbackOutBase
    rw [F.1]
  have mem : c.mem=b.mem := F.2.1
  have hc0 : c.mem.canWrite (fallbackOutBase c) 8=true := by rw [mem,base]; exact h.ho0
  have hc1 : c.mem.canWrite (c.regs.read 9) 4=true := by rw [mem,F.1]; exact h.ho1
  have xy := B.1
  rw [h.x,h.y,h.denominator] at xy
  have z := B.2
  rw [h.denominator] at z
  have minimum : c.readVReg64 0=signedDisparity64 (BitVec.ofNat 16 m.val) := F.2.2.2.1.trans h.min
  have disp : c.readVReg64 2=signedDisparity64 (BitVec.ofNat 16 d.val) := F.2.2.2.2.trans h.disp
  have sentinel : (c.regs.read 25).truncate 32=0x461c4000 := by rw [F.1]; exact h.sentinel
  have P := fallback_xy_lanes (axis32 width.val x.val) (evalFpCvt32To64 (axis32 height.val y.val))
    (fallbackDenominator64 (BitVec.ofNat 16 d.val))
  have Z : fallbackSelectedZ c=(fallbackResult width height x y d m).2.2 := by
    unfold fallbackSelectedZ fallbackResult
    rw [minimum,disp,caller_minimum_compare d m,sentinel,z]
    have r := ordered_inputs 0x408f400000000000 ⟨1000,by decide +kernel⟩ d
    dsimp only at r
    rw [mul_comm_order _ _ r.2 r.1]
    by_cases hd : d=m <;> simp [hd]
  have hx : lane32 (c.readVReg128 4) 0=(fallbackResult width height x y d m).1 := by
    rw [xy]
    exact P.1
  have hy : lane32 (c.readVReg128 4) 1=(fallbackResult width height x y d m).2.1 := by
    rw [xy]
    exact P.2
  have R := fallback_store_results c _ _ _ hc0 hc1 hx hy Z
  rw [base,mem] at R
  unfold fallbackOutcome
  rw [exec_append]
  exact R

private theorem fallback_load_cut (s a : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackHead s width height x y d m)
    (A : a.readVReg64 2=signedDisparity64 (BitVec.ofNat 16 d.val) ∧
      a.readVReg64 3=fallbackDenominator64 (BitVec.ofNat 16 d.val) ∧ a.mem=s.mem)
    (F : (∀ r : BitVec 5, r≠12 → a.regs.read r=s.regs.read r) ∧ a.mem=s.mem ∧
       a.status=s.status ∧ (∀ r : BitVec 5, r≠2 → r≠3 → a.readVReg64 r=s.readVReg64 r)) :
    let b := execWords [0xbd400164] a
    FallbackArithmeticHead b width height x y d m ∧ fallbackOutBase b=fallbackOutBase s ∧ b.mem=s.mem := by
  have ha : a.mem.canRead (a.regs.read 11) 4=true := by
    rw [F.2.1,F.1 11 (by decide)]
    exact h.hr
  let b := (a.writeVReg32 4 (a.mem.read32 (a.regs.read 11))).advancePC
  have hb (r : BitVec 5) : b.regs.read r=a.regs.read r := rfl
  have hbm : b.mem=a.mem := rfl
  have hbf (r : BitVec 5) (hr : r≠4) : b.readVReg64 r=a.readVReg64 r := by
    change (if r=4 then _ else a.readVReg128 r).truncate 64 = _
    rw [ite_eq_right hr]
    rfl
  have base : fallbackOutBase b=fallbackOutBase s := by
    unfold fallbackOutBase
    rw [hb,F.1 9 (by decide)]
  have mem : b.mem=s.mem := hbm.trans F.2.1
  dsimp only
  rw [load_x a ha]
  refine ⟨⟨(hbf 2 (by decide)).trans A.1,(hbf 3 (by decide)).trans A.2.1,?_,?_,?_,?_,?_,?_,?_,?_⟩,base,mem⟩
  · rw [hbf 14 (by decide),F.2.2.2 14 (by decide) (by decide)]; exact h.one
  · rw [hb,F.1 21 (by decide)]; exact h.z
  · rw [hb,F.1 25 (by decide)]; exact h.sentinel
  · rw [hbf 0 (by decide),F.2.2.2 0 (by decide) (by decide)]; exact h.min
  · rw [hbf 1 (by decide),F.2.2.2 1 (by decide) (by decide)]; exact h.y
  · change ((a.mem.read32 (a.regs.read 11)).zeroExtend 128).truncate 32 = _
    rw [F.2.1,F.1 11 (by decide),h.x]
    simp
  · rw [mem,base]; exact h.ho0
  · rw [mem,hb,F.1 9 (by decide)]; exact h.ho1

theorem fallback_prefix (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackHead s width height x y d m) :
    let b := execWords (callerFallbackDenominatorWords++[0xbd400164]) s
    FallbackArithmeticHead b width height x y d m ∧ fallbackOutBase b=fallbackOutBase s ∧ b.mem=s.mem := by
  dsimp only
  rw [exec_append]
  exact fallback_load_cut s _ width height x y d m h
    (caller_fallback_denominator s (BitVec.ofNat 16 d.val) h.d h.cap)
    (fallback_denominator_frame s)

theorem fallback_replacement_exact (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (d m : Fin 65536) (h : FallbackHead s width height x y d m) :
    fallbackOutcome s (execWords callerFallbackWords s) (fallbackResult width height x y d m) := by
  let b := execWords (callerFallbackDenominatorWords++[0xbd400164]) s
  have P := fallback_prefix s width height x y d m h
  have R := fallback_arith_to_store b width height x y d m P.1
  have E : callerFallbackWords =
      (callerFallbackDenominatorWords++[0xbd400164])++(fallbackArithmeticWords++fallbackStoreWords) := by decide
  rw [E,exec_append]
  unfold fallbackOutcome at R ⊢
  rw [P.2.1,P.2.2] at R
  exact R

end StereoApprox.Canonical
