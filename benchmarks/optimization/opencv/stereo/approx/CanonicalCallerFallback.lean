import CanonicalCallerELF
import CanonicalFastRun

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.FP StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def callerFallbackDenominatorWords := callerFallbackWords.take 4

/-- The caller's signed-short normalization restores the original signed
disparity before multiplying it by the binary64 constant. -/
theorem caller_fallback_denominator (s : Arm64.State) (d : BitVec 16)
    (hd : (s.regs.read 12).truncate 16 = d)
    (hc : s.readVReg64 13 = 0x3fe4000000000000) :
    let t := execWords callerFallbackDenominatorWords s
    t.readVReg64 2 = evalIntToFp64_32 false (d.signExtend 32) ∧
    t.readVReg64 3 = fallbackDenominator64 d ∧ t.mem = s.mem := by
  dsimp only
  have H : (execWords (callerFallbackWords.take 2) s).regs.read 12 =
      (d.signExtend 32).zeroExtend 64 := by
    rw [← hd]
    have E (v : BitVec 64) : evalBitfield .W32 .SBFM (v &&& 0xffff) (v &&& 0xffff) 0 15 =
        ((v.truncate 16).signExtend 32).zeroExtend 64 := by
      unfold evalBitfield
      simp only [show Nat.shiftLeft 1 16 - 1 = 65535 by decide]
      bv_decide
    change _ = _
    have F : execWords (callerFallbackWords.take 2) s =
      ((s.writeReg32 (.gpr 12) ((s.regs.read 12).truncate 16 |>.zeroExtend 32)).advancePC.writeReg32
        (.gpr 12) (((s.regs.read 12).truncate 16).signExtend 32)).advancePC := by
      have M (v : BitVec 64) : (v.truncate 32 &&& 0xffff#32) = (v.truncate 16).zeroExtend 32 := by bv_decide
      have I : execWords [0x12003d8c] s =
        (s.writeReg32 (.gpr 12) ((s.regs.read 12).truncate 16 |>.zeroExtend 32)).advancePC := by
        change (s.writeReg .W32 (.gpr 12) (evalLogical .W32 .AND (s.readReg .W32 (.gpr 12)) 0x0000ffff0000ffff s.pstate).1).advancePC = _
        simp only [evalLogical,State.readReg,State.readReg32,State.readReg64,State.writeReg]
        have L (v : BitVec 64) : (((v.truncate 32).zeroExtend 64 &&& 0x0000ffff0000ffff#64).truncate 32).zeroExtend 64 =
            ((v.truncate 16).zeroExtend 32).zeroExtend 64 := by bv_decide
        change State.advancePC (s.writeReg64 (.gpr 12)
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (s.regs.read 12)) &&& 0x0000ffff0000ffff#64)))))) = _
        rw [L]
        simp [State.writeReg32]
      rw [show callerFallbackWords.take 2 = [0x12003d8c,0x13003d8c] by decide,exec_cons,I]
      have J (v : BitVec 64) : (evalBitfield .W32 .SBFM (v &&& 0xffff) (v &&& 0xffff) 0 15).truncate 32 =
          (v.truncate 16).signExtend 32 := by rw [E]; simp
      let q := (s.writeReg32 (.gpr 12) ((s.regs.read 12).truncate 16 |>.zeroExtend 32)).advancePC
      change (q.writeReg32 (.gpr 12) ((evalBitfield .W32 .SBFM (q.readReg .W32 (.gpr 12)) (q.readReg .W32 (.gpr 12)) 0 15).truncate 32)).advancePC = _
      have K : q.readReg .W32 (.gpr 12) = s.regs.read 12 &&& 0xffff := by
        change (((((s.regs.read 12).truncate 16).zeroExtend 32).zeroExtend 64).truncate 32).zeroExtend 64 = _
        have Q (v : BitVec 64) : ((((v.truncate 16).zeroExtend 32).zeroExtend 64).truncate 32).zeroExtend 64 = v &&& 0xffff := by bv_decide
        exact Q _
      rw [K,J]
    rw [F]
    rfl
  rw [show callerFallbackDenominatorWords = callerFallbackWords.take 2 ++ [0x1e620182,0x1e6d0843] by decide,exec_append]
  let a := execWords (callerFallbackWords.take 2) s
  have A : execWords [0x1e620182] a =
    ((a.writeVReg64 2 (evalIntToFp64_32 false ((a.regs.read 12).truncate 32))).orFpsr
      (evalIntToFpFlags64_32 false ((a.regs.read 12).truncate 32))).advancePC := by rfl
  have B (q : Arm64.State) : execWords [0x1e6d0843] q =
      ((q.writeVReg64 3 (fpMul64 (q.readVReg64 2) (q.readVReg64 13))).orFpsr
        (fpMul64Flags (q.readVReg64 2) (q.readVReg64 13))).advancePC := rfl
  change _ = _ at H
  have ha : a.regs.read 12 = (d.signExtend 32).zeroExtend 64 := H
  have hc' : a.readVReg64 13 = 0x3fe4000000000000 := hc
  rw [exec_cons,A,B]
  refine ⟨?_,?_,rfl⟩
  · change ((evalIntToFp64_32 false ((a.regs.read 12).truncate 32)).zeroExtend 128).truncate 64 = _
    rw [ha]; simp
  · change ((fpMul64 (((evalIntToFp64_32 false ((a.regs.read 12).truncate 32)).zeroExtend 128).truncate 64) (a.readVReg64 13)).zeroExtend 128).truncate 64 = _
    rw [ha,hc']; simp [fallbackDenominator64]


private theorem effect_1e22c084 (s : Arm64.State) : execWords [0x1e22c084] s =
    ((s.writeVReg128 4 ((evalFpCvt32To64 (s.readVReg32 4)).zeroExtend 128)).orFpsr (evalFpCvt32To64Flags (s.readVReg32 4))).advancePC := by rfl

private theorem read_1e22c084 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e22c084] s).readVReg128 r = if r=4 then (evalFpCvt32To64 (s.readVReg32 4)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e22c084]
  rfl

private theorem effect_1e6319c3 (s : Arm64.State) : execWords [0x1e6319c3] s =
    ((s.writeVReg128 3 ((evalFp2Op64 1 (s.readVReg64 14) (s.readVReg64 3)).zeroExtend 128)).orFpsr (evalFp2OpFlags64 1 (s.readVReg64 14) (s.readVReg64 3))).advancePC := by rfl

private theorem read_1e6319c3 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e6319c3] s).readVReg128 r = if r=3 then (evalFp2Op64 1 (s.readVReg64 14) (s.readVReg64 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e6319c3]
  rfl

private theorem effect_4fc39084 (s : Arm64.State) : execWords [0x4fc39084] s =
    ((s.writeVReg128 4 ((simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 3)).1)).orFpsr ((simdFpElem true true 0#2 2#2 (s.readVReg128 4) (s.readVReg128 4) (s.readVReg128 3)).2)).advancePC := by rfl

private theorem read_4fc39084 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x4fc39084] s).readVReg128 r = if r=4 then (simdFpElem true true 0#2 2#2 0 (s.readVReg128 4) (s.readVReg128 3)).1 else s.readVReg128 r := by
  rw [effect_4fc39084]
  rfl

private theorem effect_0e616884 (s : Arm64.State) : execWords [0x0e616884] s =
    ((s.writeVReg128 4 ((simdFpCvt64 false true 0 (s.readVReg128 4)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 4) (s.readVReg128 4)).2)).advancePC := by rfl

private theorem read_0e616884 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x0e616884] s).readVReg128 r = if r=4 then (simdFpCvt64 false true 0 (s.readVReg128 4)).1 else s.readVReg128 r := by
  rw [effect_0e616884]
  rfl

private theorem effect_9e6702a5 (s : Arm64.State) : execWords [0x9e6702a5] s =
    (s.writeVReg128 5 ((s.regs.read 21).zeroExtend 128)).advancePC := by rfl

private theorem read_9e6702a5 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x9e6702a5] s).readVReg128 r = if r=5 then (s.regs.read 21).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_9e6702a5]
  rfl

private theorem effect_1e650863 (s : Arm64.State) : execWords [0x1e650863] s =
    ((s.writeVReg128 3 ((fpMul64 (s.readVReg64 3) (s.readVReg64 5)).zeroExtend 128)).orFpsr (fpMul64Flags (s.readVReg64 3) (s.readVReg64 5))).advancePC := by rfl

private theorem read_1e650863 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e650863] s).readVReg128 r = if r=3 then (fpMul64 (s.readVReg64 3) (s.readVReg64 5)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e650863]
  rfl

private theorem effect_1e624063 (s : Arm64.State) : execWords [0x1e624063] s =
    ((s.writeVReg128 3 ((evalFpCvt64To32 (s.readVReg64 3)).zeroExtend 128)).orFpsr (evalFpCvt64To32Flags (s.readVReg64 3))).advancePC := by rfl

private theorem read_1e624063 (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x1e624063] s).readVReg128 r = if r=3 then (evalFpCvt64To32 (s.readVReg64 3)).zeroExtend 128 else s.readVReg128 r := by
  rw [effect_1e624063]
  rfl


private theorem insert_y (s : Arm64.State) : execWords [0x6e180424] s =
    (s.writeVReg128 4 (s.readVReg64 1 ++ s.readVReg64 4)).advancePC := by
  change (s.writeVReg128 4 ((s.readVReg128 4 &&& 0xffffffffffffffff#128) |||
    ((getSimdLane (s.readVReg128 1) 64 0) <<< 64))).advancePC = _
  have H (x y : BitVec 128) : (x &&& 0xffffffffffffffff#128) |||
      ((getSimdLane y 64 0) <<< 64) = y.truncate 64 ++ x.truncate 64 := by
    unfold getSimdLane
    bv_decide
  rw [H]; rfl

private theorem read_insert (s : Arm64.State) (r : BitVec 5) :
    (execWords [0x6e180424] s).readVReg128 r =
    if r=4 then s.readVReg64 1 ++ s.readVReg64 4 else s.readVReg128 r := by
  rw [insert_y]
  rfl

def fallbackArithmeticWords := (callerFallbackWords.drop 5).take 8

def fallbackXY (x : BitVec 32) (y w : BitVec 64) : BitVec 128 :=
  let r := evalFp2Op64 1 0x3ff0000000000000 w
  (simdFpCvt64 false true 0 (simdFpElem true true 0#2 2#2 0
    (y ++ evalFpCvt32To64 x) (r.zeroExtend 128)).1).1

theorem caller_fallback_arithmetic (s : Arm64.State)
    (h1 : s.readVReg64 14 = 0x3ff0000000000000)
    (hz : s.regs.read 21 = 0x408f400000000000) :
    let t := execWords fallbackArithmeticWords s
    t.readVReg128 4 = fallbackXY (s.readVReg32 4) (s.readVReg64 1) (s.readVReg64 3) ∧
    t.readVReg32 3 = evalFpCvt64To32 (fpMul64
       (evalFp2Op64 1 0x3ff0000000000000 (s.readVReg64 3)) 0x408f400000000000) := by
  simp (config := {decide := true}) only [fallbackArithmeticWords,callerFallbackWords,List.drop,List.take,
    exec_cons,read_1e22c084,read_insert,read_1e6319c3,read_4fc39084,read_0e616884,
    read_9e6702a5,read_1e650863,read_1e624063,State.readVReg32,State.readVReg64,ite_true,ite_false,
    fallbackXY] at h1 ⊢
  rw [h1]
  have H : (execWords [0x0e616884] (execWords [0x4fc39084] (execWords [0x1e6319c3]
      (execWords [0x6e180424] (execWords [0x1e22c084] s))))).regs.read 21 = s.regs.read 21 := rfl
  rw [H,hz]
  simp

private theorem fallback_pair0 (a b : BitVec 64) : lane64 (a ++ b) 0 = b := by
  unfold lane64 getSimdLane
  bv_decide
private theorem fallback_pair1 (a b : BitVec 64) : lane64 (a ++ b) 1 = a := by
  unfold lane64 getSimdLane
  bv_decide
private theorem fallback_extend0 (a : BitVec 64) : lane64 (a.zeroExtend 128) 0 = a := by
  unfold lane64 getSimdLane
  bv_decide

theorem fallback_xy_lanes (x : BitVec 32) (y w : BitVec 64) :
    let r := evalFp2Op64 1 0x3ff0000000000000 w
    lane32 (fallbackXY x y w) 0 = evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 x) r) ∧
    lane32 (fallbackXY x y w) 1 = evalFpCvt64To32 (fpMul64 y r) := by
  dsimp only
  unfold fallbackXY
  rw [narrow_lane _ 0 (by decide),narrow_lane _ 1 (by decide),
    mul64_elem0 _ _ 0 (by decide),mul64_elem0 _ _ 1 (by decide),
    fallback_pair0,fallback_pair1,fallback_extend0]
  exact ⟨rfl,rfl⟩

private def preservesFallback (s t : Arm64.State) : Prop :=
  t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
  t.readVReg64 0=s.readVReg64 0 ∧ t.readVReg64 2=s.readVReg64 2

private theorem preserves_trans (a b c : Arm64.State) (h : preservesFallback a b)
    (k : preservesFallback b c) : preservesFallback a c :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.1.trans h.2.2.1,
    k.2.2.2.1.trans h.2.2.2.1,k.2.2.2.2.trans h.2.2.2.2⟩

private theorem preserves_words (ws : List (BitVec 32)) (s : Arm64.State)
    (h : ∀ w ∈ ws, ∀ q, preservesFallback q (execWords [w] q)) :
    preservesFallback s (execWords ws s) := by
  induction ws generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons w ws ih =>
    have E : execWords (w::ws) s=execWords ws (execWords [w] s) := rfl
    rw [E]
    exact preserves_trans _ _ _ (h w (by simp) s) (ih _ (fun v hv q => h v (by simp [hv]) q))

/-- FP-only slice preserves all GPRs, memory, and incoming minimum operands. -/
theorem fallback_arithmetic_frame (s : Arm64.State) :
    let t := execWords fallbackArithmeticWords s
    t.regs=s.regs ∧ t.mem=s.mem ∧ t.status=s.status ∧
    t.readVReg64 0=s.readVReg64 0 ∧ t.readVReg64 2=s.readVReg64 2 := by
  apply preserves_words
  intro w hw q
  have H : fallbackArithmeticWords = [0x1e22c084,0x6e180424,0x1e6319c3,0x4fc39084,
    0x0e616884,0x9e6702a5,0x1e650863,0x1e624063] := by decide
  rw [H] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The arithmetic slice preserves the row constants and minimum. -/
theorem fallback_arithmetic_live (s : Arm64.State) :
    let t := execWords fallbackArithmeticWords s
    t.readVReg64 0=s.readVReg64 0 ∧ t.readVReg64 1=s.readVReg64 1 ∧
    t.readVReg64 13=s.readVReg64 13 ∧ t.readVReg64 14=s.readVReg64 14 := by
  have H : ∀ (ws : List (BitVec 32)) (q : Arm64.State),
      (∀ w ∈ ws, ∀ a, let b := execWords [w] a
        b.readVReg64 0=a.readVReg64 0 ∧ b.readVReg64 1=a.readVReg64 1 ∧
        b.readVReg64 13=a.readVReg64 13 ∧ b.readVReg64 14=a.readVReg64 14) →
      let b := execWords ws q
      b.readVReg64 0=q.readVReg64 0 ∧ b.readVReg64 1=q.readVReg64 1 ∧
      b.readVReg64 13=q.readVReg64 13 ∧ b.readVReg64 14=q.readVReg64 14 := by
    intro ws
    induction ws with
    | nil => intro q _; exact ⟨rfl,rfl,rfl,rfl⟩
    | cons w ws ih =>
      intro q h
      have a := h w (by simp) q
      have b := ih (execWords [w] q) (fun v hv => h v (by simp [hv]))
      exact ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩
  apply H
  intro w hw q
  rw [show fallbackArithmeticWords = [0x1e22c084,0x6e180424,0x1e6319c3,0x4fc39084,
    0x0e616884,0x9e6702a5,0x1e650863,0x1e624063] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- The denominator prefix only clobbers x12 and v2/v3. -/
theorem fallback_denominator_frame (s : Arm64.State) :
    let t := execWords callerFallbackDenominatorWords s
    (∀ r : BitVec 5, r≠12 → t.regs.read r=s.regs.read r) ∧
    t.mem=s.mem ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠2 → r≠3 → t.readVReg64 r=s.readVReg64 r) := by
  dsimp only
  refine ⟨?_,rfl,rfl,?_⟩
  · intro r hr
    change (if r=12 then _ else if r=12 then _ else s.regs.read r) = _
    rw [ite_eq_right hr,ite_eq_right hr]
  · intro r h2 h3
    change ((if r=3 then _ else if r=2 then _ else s.readVReg128 r).truncate 64) = _
    rw [ite_eq_right h3,ite_eq_right h2]
    rfl

private theorem pc_words (ws : List (BitVec 32)) (s : Arm64.State)
    (h : ∀ w ∈ ws, ∀ q, (execWords [w] q).pc=q.pc+4#64) :
    (execWords ws s).pc=s.pc+BitVec.ofNat 64 (4*ws.length) := by
  induction ws generalizing s with
  | nil => simp [execWords]
  | cons w ws ih =>
    have E : execWords (w::ws) s=execWords ws (execWords [w] s) := rfl
    rw [E,ih _ (fun v hv q => h v (by simp [hv]) q),h w (by simp)]
    simp only [List.length_cons,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    congr 1
    bv_omega

theorem fallback_arithmetic_pc (s : Arm64.State) :
    (execWords fallbackArithmeticWords s).pc=s.pc+32#64 := by
  have H : fallbackArithmeticWords = [0x1e22c084,0x6e180424,0x1e6319c3,0x4fc39084,
    0x0e616884,0x9e6702a5,0x1e650863,0x1e624063] := by decide
  rw [H]
  apply pc_words
  intro w hw q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem fallback_denominator_pc (s : Arm64.State) :
    (execWords callerFallbackDenominatorWords s).pc=s.pc+16#64 := by
  rw [show callerFallbackDenominatorWords = [0x12003d8c,0x13003d8c,0x1e620182,0x1e6d0843] by decide]
  apply pc_words
  intro w hw q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> rfl

theorem fallback_after_load_prefix (s : State) (j : Fin 9) :
    let t := execWords (fallbackArithmeticWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have H : ∀ w ∈ fallbackArithmeticWords, ∀ q, preservesFallback q (execWords [w] q) := by
    intro w hw q
    rw [show fallbackArithmeticWords = [0x1e22c084,0x6e180424,0x1e6319c3,0x4fc39084,
      0x0e616884,0x9e6702a5,0x1e650863,0x1e624063] by decide] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have F := preserves_words (fallbackArithmeticWords.take j.val) s
    (fun w hw q => H w (List.mem_of_mem_take hw) q)
  refine ⟨F.2.1,F.2.2.1,?_⟩
  have P := pc_words (fallbackArithmeticWords.take j.val) s (fun w hw q => by
    have K := List.mem_of_mem_take hw
    rw [show fallbackArithmeticWords = [0x1e22c084,0x6e180424,0x1e6319c3,0x4fc39084,
      0x0e616884,0x9e6702a5,0x1e650863,0x1e624063] by decide] at K
    simp only [List.mem_cons,List.not_mem_nil,or_false] at K
    rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  have L : (fallbackArithmeticWords.take j.val).length=j.val := by
    simp [fallbackArithmeticWords,callerFallbackWords]; have := j.isLt; omega
  rw [L] at P
  exact P

end StereoApprox.Canonical
