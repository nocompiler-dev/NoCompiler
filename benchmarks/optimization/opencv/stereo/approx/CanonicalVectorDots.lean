import CanonicalVectorBody

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

/-- The actual contiguous vector dot-product slice, including the intervening
stack load. Entry follows the two-column conversion and disparity load. -/
def vectorDotsWords := (standardVectorWords.drop 3).take 28

def vectorXDot (s : Arm64.State) := vectorDot (s.readVReg128 13) (s.readVReg128 31) (widen (s.readVReg128 14))
  (s.readVReg128 1) (s.readVReg128 2) (s.readVReg128 3) (s.readVReg128 30)
def vectorYDot (s : Arm64.State) := vectorDot (s.readVReg128 13) (s.readVReg128 31) (widen (s.readVReg128 14))
  (s.readVReg128 5) (s.readVReg128 6) (s.readVReg128 7) (s.readVReg128 29)
def vectorZDot (s : Arm64.State) := vectorDot (s.readVReg128 13) (s.readVReg128 31) (widen (s.readVReg128 14))
  (s.readVReg128 17) (s.readVReg128 18) (s.readVReg128 19) (s.mem.read128 (s.sp+176#64))
def vectorWDot (s : Arm64.State) := vectorDot (s.readVReg128 13) (s.readVReg128 31) (widen (s.readVReg128 14))
  (s.readVReg128 21) (s.readVReg128 22) (s.readVReg128 23) (s.mem.read128 (s.sp+160#64))

private theorem pair_frame (s : Arm64.State) (v w : BitVec 128) :
    RegisterFrame s ((s.writeVReg128 27 v).writeVReg128 26 w).advancePC [27,26] 4 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j hj
  have hn : j≠27 ∧ j≠26 := by simpa using hj
  change (if j=26 then w else if j=27 then v else s.readVReg128 j) = _
  rw [ite_eq_right hn.2,ite_eq_right hn.1]

/-- Exact register dataflow through all four vector homogeneous dots, FP32
narrowing, Z widening and FP64 reciprocal, with the actual translated Q
constants read from the stack. -/
theorem vector_dots (s : Arm64.State)
    (ha : s.spAligned = true)
    (h0 : s.mem.canRead (s.sp+160#64) 16 = true) (h1 : s.mem.canRead (s.sp+176#64) 16 = true) :
    let t := execWords vectorDotsWords s
    t.readVReg128 9 = divide 0x3ff00000000000003ff0000000000000 (vectorWDot s) ∧
    t.readVReg128 13 = narrow (vectorXDot s) ∧
    t.readVReg128 10 = narrow (vectorYDot s) ∧
    t.readVReg128 11 = widen (narrow (vectorZDot s)) ∧
    t.readVReg128 14 = widen (s.readVReg128 14) ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc+112#64 ∧ t.readVReg128 12 = s.readVReg128 12 := by
  let a := execWords vectorDotPrefixWords s
  let b := execWords vectorTranslationWords a
  let t := execWords vectorDotSuffixWords b
  have A := vector_dot_prefix s
  have AF := dotPrefixFrame s
  have AH : a.spAligned = true := by unfold State.spAligned at *; rw [AF.sp]; exact ha
  have h0' : a.mem.canRead (a.sp+160#64) 16 = true := by rw [AF.mem,AF.sp]; exact h0
  have h1' : a.mem.canRead (a.sp+176#64) 16 = true := by rw [AF.mem,AF.sp]; exact h1
  have BE : b = ((a.writeVReg128 27 (a.mem.read128 (a.sp+160#64))).writeVReg128 26 (a.mem.read128 (a.sp+176#64))).advancePC :=
    vector_translation_load a AH h0' h1'
  have BF := pair_frame a (a.mem.read128 (a.sp+160#64)) (a.mem.read128 (a.sp+176#64))
  rw [← BE] at BF
  have b27 : b.readVReg128 27 = s.mem.read128 (s.sp+160#64) := by rw [BE]; change a.mem.read128 (a.sp+160#64) = _; rw [AF.mem,AF.sp]
  have b26 : b.readVReg128 26 = s.mem.read128 (s.sp+176#64) := by rw [BE]; change a.mem.read128 (a.sp+176#64) = _; rw [AF.mem,AF.sp]
  have bl (j : BitVec 5) (h26 : j ≠ 26) (h27 : j ≠ 27) : b.readVReg128 j = a.readVReg128 j :=
    BF.live j (by simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,not_or,not_false_eq_true,and_true] using And.intro h27 h26)
  have B := vector_dot_suffix b
  dsimp only at B
  change t.readVReg128 9 = _ ∧ t.readVReg128 13 = _ ∧ t.readVReg128 10 = _ ∧ t.readVReg128 11 = _ at B
  rw [b27,b26] at B
  rw [bl 9 (by decide) (by decide),bl 30 (by decide) (by decide),bl 15 (by decide) (by decide),
    bl 31 (by decide) (by decide),bl 2 (by decide) (by decide),bl 14 (by decide) (by decide),
    bl 3 (by decide) (by decide),bl 29 (by decide) (by decide),bl 10 (by decide) (by decide),
    bl 6 (by decide) (by decide),bl 7 (by decide) (by decide),bl 11 (by decide) (by decide),
    bl 13 (by decide) (by decide),bl 17 (by decide) (by decide),bl 18 (by decide) (by decide),bl 19 (by decide) (by decide)] at B
  rw [A.1,A.2.1,A.2.2.1,A.2.2.2.1,A.2.2.2.2] at B
  rw [AF.live 30 (by decide),AF.live 31 (by decide),AF.live 2 (by decide),AF.live 3 (by decide),
    AF.live 29 (by decide),AF.live 6 (by decide),AF.live 7 (by decide),AF.live 13 (by decide),
    AF.live 17 (by decide),AF.live 18 (by decide),AF.live 19 (by decide)] at B
  have TF := dotSuffixFrame b
  have H : execWords vectorDotsWords s = t := by
    rw [show vectorDotsWords = vectorDotPrefixWords ++ vectorTranslationWords ++ vectorDotSuffixWords by decide,exec_append,exec_append]
  dsimp only
  rw [H]
  refine ⟨B.1,B.2.1,B.2.2.1,B.2.2.2,?_,TF.regs.trans (BF.regs.trans AF.regs),TF.mem.trans (BF.mem.trans AF.mem),
    TF.sp.trans (BF.sp.trans AF.sp),TF.status.trans (BF.status.trans AF.status),?_,?_⟩
  · rw [TF.live 14 (by decide),bl 14 (by decide) (by decide),A.1]
  · rw [TF.pc,BF.pc,AF.pc]; bv_omega
  · exact (TF.live 12 (by decide)).trans ((BF.live 12 (by decide)).trans (AF.live 12 (by decide)))

set_option maxHeartbeats 1000000 in
theorem vector_dots_live (s : Arm64.State) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+160#64) 16=true) (h1 : s.mem.canRead (s.sp+176#64) 16=true)
    (r : BitVec 5)
    (hr0 : r ∉ dotPrefixPairs.map Prod.snd) (hr1 : r ∉ dotSuffixPairs.map Prod.snd)
    (h26 : r≠26) (h27 : r≠27) :
    (execWords vectorDotsWords s).readVReg128 r=s.readVReg128 r := by
  let a := execWords vectorDotPrefixWords s
  let b := execWords vectorTranslationWords a
  have AF := dotPrefixFrame s
  have AH : a.spAligned = true := by unfold State.spAligned at *; rw [AF.sp]; exact ha
  have h0' : a.mem.canRead (a.sp+160#64) 16 = true := by rw [AF.mem,AF.sp]; exact h0
  have h1' : a.mem.canRead (a.sp+176#64) 16 = true := by rw [AF.mem,AF.sp]; exact h1
  have BE : b = ((a.writeVReg128 27 (a.mem.read128 (a.sp+160#64))).writeVReg128 26 (a.mem.read128 (a.sp+176#64))).advancePC :=
    vector_translation_load a AH h0' h1'
  have BF := pair_frame a (a.mem.read128 (a.sp+160#64)) (a.mem.read128 (a.sp+176#64))
  rw [← BE] at BF
  rw [show vectorDotsWords=vectorDotPrefixWords++vectorTranslationWords++vectorDotSuffixWords by decide,
    exec_append,exec_append]
  exact ((dotSuffixFrame b).live r hr1).trans
    ((BF.live r (by simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,not_or,not_false_eq_true,and_true] using And.intro h27 h26)).trans (AF.live r hr0))

end StereoApprox.Canonical
