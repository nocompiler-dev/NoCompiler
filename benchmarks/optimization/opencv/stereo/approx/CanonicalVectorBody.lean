import CanonicalVectorLanes
import RowBody
import CanonicalVectorFrame

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem read_write (s : Arm64.State) (r d : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 d v).readVReg128 r = if r=d then v else s.readVReg128 r := rfl
private theorem read_advance (s : Arm64.State) (r : BitVec 5) : s.advancePC.readVReg128 r = s.readVReg128 r := rfl
private theorem read_flags (s : Arm64.State) (r : BitVec 5) (v : BitVec 32) : (s.orFpsr v).readVReg128 r = s.readVReg128 r := rfl

/-- Compact names for the actual evaluator operations on two binary64 lanes. -/
def fmla (a x c : BitVec 128) := (simdFpElem true true 0#2 0#2 a x c).1

def add (a b : BitVec 128) := (simdFpThreeSame true false 1#2 26#5 0 a b).1

def divide (a b : BitVec 128) := (simdFpThreeSame true true 1#2 31#5 0 a b).1

def narrow (a : BitVec 128) := (simdFpCvt64 false true 0 a).1

def widen (a : BitVec 128) := (simdFpCvt64 false false 0 a).1

private theorem effect_6f00e40f (s : Arm64.State) : execWords [0x6f00e40f] s = (s.writeVReg128 15 (0)).advancePC := by rfl
private theorem read_6f00e40f (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6f00e40f] s).readVReg128 j = if j=15 then 0 else s.readVReg128 j := by
  rw [effect_6f00e40f,read_advance,read_write]

private theorem effect_6f00e40a (s : Arm64.State) : execWords [0x6f00e40a] s = (s.writeVReg128 10 (0)).advancePC := by rfl
private theorem read_6f00e40a (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6f00e40a] s).readVReg128 j = if j=10 then 0 else s.readVReg128 j := by
  rw [effect_6f00e40a,read_advance,read_write]

private theorem effect_6f00e40b (s : Arm64.State) : execWords [0x6f00e40b] s = (s.writeVReg128 11 (0)).advancePC := by rfl
private theorem read_6f00e40b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6f00e40b] s).readVReg128 j = if j=11 then 0 else s.readVReg128 j := by
  rw [effect_6f00e40b,read_advance,read_write]

private theorem effect_0e6179ce (s : Arm64.State) : execWords [0x0e6179ce] s = ((s.writeVReg128 14 ((simdFpCvt64 false false 0 (s.readVReg128 14)).1)).orFpsr ((simdFpCvt64 false false (s.readVReg128 14) (s.readVReg128 14)).2)).advancePC := by rfl
private theorem read_0e6179ce (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e6179ce] s).readVReg128 j = if j=14 then (simdFpCvt64 false false 0 (s.readVReg128 14)).1 else s.readVReg128 j := by
  rw [effect_0e6179ce,read_advance,read_flags,read_write]

private theorem effect_6f00e409 (s : Arm64.State) : execWords [0x6f00e409] s = (s.writeVReg128 9 (0)).advancePC := by rfl
private theorem read_6f00e409 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6f00e409] s).readVReg128 j = if j=9 then 0 else s.readVReg128 j := by
  rw [effect_6f00e409,read_advance,read_write]

private theorem effect_4fd511a9 (s : Arm64.State) : execWords [0x4fd511a9] s = ((s.writeVReg128 9 ((simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 13) (s.readVReg128 21)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 13) (s.readVReg128 21)).2)).advancePC := by rfl
private theorem read_4fd511a9 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fd511a9] s).readVReg128 j = if j=9 then (simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 13) (s.readVReg128 21)).1 else s.readVReg128 j := by
  rw [effect_4fd511a9,read_advance,read_flags,read_write]

private theorem effect_4fc111af (s : Arm64.State) : execWords [0x4fc111af] s = ((s.writeVReg128 15 ((simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 13) (s.readVReg128 1)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 13) (s.readVReg128 1)).2)).advancePC := by rfl
private theorem read_4fc111af (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fc111af] s).readVReg128 j = if j=15 then (simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 13) (s.readVReg128 1)).1 else s.readVReg128 j := by
  rw [effect_4fc111af,read_advance,read_flags,read_write]

private theorem effect_4fd613e9 (s : Arm64.State) : execWords [0x4fd613e9] s = ((s.writeVReg128 9 ((simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 31) (s.readVReg128 22)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 31) (s.readVReg128 22)).2)).advancePC := by rfl
private theorem read_4fd613e9 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fd613e9] s).readVReg128 j = if j=9 then (simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 31) (s.readVReg128 22)).1 else s.readVReg128 j := by
  rw [effect_4fd613e9,read_advance,read_flags,read_write]

private theorem effect_4fd711c9 (s : Arm64.State) : execWords [0x4fd711c9] s = ((s.writeVReg128 9 ((simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 14) (s.readVReg128 23)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 14) (s.readVReg128 23)).2)).advancePC := by rfl
private theorem read_4fd711c9 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fd711c9] s).readVReg128 j = if j=9 then (simdFpElem true true 0#2 0#2 (s.readVReg128 9) (s.readVReg128 14) (s.readVReg128 23)).1 else s.readVReg128 j := by
  rw [effect_4fd711c9,read_advance,read_flags,read_write]

private theorem effect_4fc511aa (s : Arm64.State) : execWords [0x4fc511aa] s = ((s.writeVReg128 10 ((simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 13) (s.readVReg128 5)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 13) (s.readVReg128 5)).2)).advancePC := by rfl
private theorem read_4fc511aa (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fc511aa] s).readVReg128 j = if j=10 then (simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 13) (s.readVReg128 5)).1 else s.readVReg128 j := by
  rw [effect_4fc511aa,read_advance,read_flags,read_write]

private theorem effect_4e69d769 (s : Arm64.State) : execWords [0x4e69d769] s = ((s.writeVReg128 9 ((simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 27) (s.readVReg128 9)).1)).orFpsr ((simdFpThreeSame true false 1#2 26#5 (s.readVReg128 9) (s.readVReg128 27) (s.readVReg128 9)).2)).advancePC := by rfl
private theorem read_4e69d769 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4e69d769] s).readVReg128 j = if j=9 then (simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 27) (s.readVReg128 9)).1 else s.readVReg128 j := by
  rw [effect_4e69d769,read_advance,read_flags,read_write]

private theorem effect_4fc213ef (s : Arm64.State) : execWords [0x4fc213ef] s = ((s.writeVReg128 15 ((simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 31) (s.readVReg128 2)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 31) (s.readVReg128 2)).2)).advancePC := by rfl
private theorem read_4fc213ef (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fc213ef] s).readVReg128 j = if j=15 then (simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 31) (s.readVReg128 2)).1 else s.readVReg128 j := by
  rw [effect_4fc213ef,read_advance,read_flags,read_write]

private theorem effect_4fd111ab (s : Arm64.State) : execWords [0x4fd111ab] s = ((s.writeVReg128 11 ((simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 13) (s.readVReg128 17)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 13) (s.readVReg128 17)).2)).advancePC := by rfl
private theorem read_4fd111ab (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fd111ab] s).readVReg128 j = if j=11 then (simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 13) (s.readVReg128 17)).1 else s.readVReg128 j := by
  rw [effect_4fd111ab,read_advance,read_flags,read_write]

private theorem effect_6f03f60d (s : Arm64.State) : execWords [0x6f03f60d] s = (s.writeVReg128 13 (0x3ff00000000000003ff0000000000000)).advancePC := by rfl
private theorem read_6f03f60d (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6f03f60d] s).readVReg128 j = if j=13 then 0x3ff00000000000003ff0000000000000 else s.readVReg128 j := by
  rw [effect_6f03f60d,read_advance,read_write]

private theorem effect_4fd213eb (s : Arm64.State) : execWords [0x4fd213eb] s = ((s.writeVReg128 11 ((simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 31) (s.readVReg128 18)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 31) (s.readVReg128 18)).2)).advancePC := by rfl
private theorem read_4fd213eb (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fd213eb] s).readVReg128 j = if j=11 then (simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 31) (s.readVReg128 18)).1 else s.readVReg128 j := by
  rw [effect_4fd213eb,read_advance,read_flags,read_write]

private theorem effect_6e69fda9 (s : Arm64.State) : execWords [0x6e69fda9] s = ((s.writeVReg128 9 ((simdFpThreeSame true true 1#2 31#5 0 (s.readVReg128 13) (s.readVReg128 9)).1)).orFpsr ((simdFpThreeSame true true 1#2 31#5 (s.readVReg128 9) (s.readVReg128 13) (s.readVReg128 9)).2)).advancePC := by rfl
private theorem read_6e69fda9 (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x6e69fda9] s).readVReg128 j = if j=9 then (simdFpThreeSame true true 1#2 31#5 0 (s.readVReg128 13) (s.readVReg128 9)).1 else s.readVReg128 j := by
  rw [effect_6e69fda9,read_advance,read_flags,read_write]

private theorem effect_4fc613ea (s : Arm64.State) : execWords [0x4fc613ea] s = ((s.writeVReg128 10 ((simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 31) (s.readVReg128 6)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 31) (s.readVReg128 6)).2)).advancePC := by rfl
private theorem read_4fc613ea (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fc613ea] s).readVReg128 j = if j=10 then (simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 31) (s.readVReg128 6)).1 else s.readVReg128 j := by
  rw [effect_4fc613ea,read_advance,read_flags,read_write]

private theorem effect_4fd311cb (s : Arm64.State) : execWords [0x4fd311cb] s = ((s.writeVReg128 11 ((simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 14) (s.readVReg128 19)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 14) (s.readVReg128 19)).2)).advancePC := by rfl
private theorem read_4fd311cb (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fd311cb] s).readVReg128 j = if j=11 then (simdFpElem true true 0#2 0#2 (s.readVReg128 11) (s.readVReg128 14) (s.readVReg128 19)).1 else s.readVReg128 j := by
  rw [effect_4fd311cb,read_advance,read_flags,read_write]

private theorem effect_4e6bd74b (s : Arm64.State) : execWords [0x4e6bd74b] s = ((s.writeVReg128 11 ((simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 26) (s.readVReg128 11)).1)).orFpsr ((simdFpThreeSame true false 1#2 26#5 (s.readVReg128 11) (s.readVReg128 26) (s.readVReg128 11)).2)).advancePC := by rfl
private theorem read_4e6bd74b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4e6bd74b] s).readVReg128 j = if j=11 then (simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 26) (s.readVReg128 11)).1 else s.readVReg128 j := by
  rw [effect_4e6bd74b,read_advance,read_flags,read_write]

private theorem effect_4fc711ca (s : Arm64.State) : execWords [0x4fc711ca] s = ((s.writeVReg128 10 ((simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 14) (s.readVReg128 7)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 14) (s.readVReg128 7)).2)).advancePC := by rfl
private theorem read_4fc711ca (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fc711ca] s).readVReg128 j = if j=10 then (simdFpElem true true 0#2 0#2 (s.readVReg128 10) (s.readVReg128 14) (s.readVReg128 7)).1 else s.readVReg128 j := by
  rw [effect_4fc711ca,read_advance,read_flags,read_write]

private theorem effect_4e6ad7aa (s : Arm64.State) : execWords [0x4e6ad7aa] s = ((s.writeVReg128 10 ((simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 29) (s.readVReg128 10)).1)).orFpsr ((simdFpThreeSame true false 1#2 26#5 (s.readVReg128 10) (s.readVReg128 29) (s.readVReg128 10)).2)).advancePC := by rfl
private theorem read_4e6ad7aa (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4e6ad7aa] s).readVReg128 j = if j=10 then (simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 29) (s.readVReg128 10)).1 else s.readVReg128 j := by
  rw [effect_4e6ad7aa,read_advance,read_flags,read_write]

private theorem effect_0e61696b (s : Arm64.State) : execWords [0x0e61696b] s = ((s.writeVReg128 11 ((simdFpCvt64 false true 0 (s.readVReg128 11)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 11) (s.readVReg128 11)).2)).advancePC := by rfl
private theorem read_0e61696b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e61696b] s).readVReg128 j = if j=11 then (simdFpCvt64 false true 0 (s.readVReg128 11)).1 else s.readVReg128 j := by
  rw [effect_0e61696b,read_advance,read_flags,read_write]

private theorem effect_4fc311cf (s : Arm64.State) : execWords [0x4fc311cf] s = ((s.writeVReg128 15 ((simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 14) (s.readVReg128 3)).1)).orFpsr ((simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 14) (s.readVReg128 3)).2)).advancePC := by rfl
private theorem read_4fc311cf (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4fc311cf] s).readVReg128 j = if j=15 then (simdFpElem true true 0#2 0#2 (s.readVReg128 15) (s.readVReg128 14) (s.readVReg128 3)).1 else s.readVReg128 j := by
  rw [effect_4fc311cf,read_advance,read_flags,read_write]

private theorem effect_4e6fd7cd (s : Arm64.State) : execWords [0x4e6fd7cd] s = ((s.writeVReg128 13 ((simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 30) (s.readVReg128 15)).1)).orFpsr ((simdFpThreeSame true false 1#2 26#5 (s.readVReg128 13) (s.readVReg128 30) (s.readVReg128 15)).2)).advancePC := by rfl
private theorem read_4e6fd7cd (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x4e6fd7cd] s).readVReg128 j = if j=13 then (simdFpThreeSame true false 1#2 26#5 0 (s.readVReg128 30) (s.readVReg128 15)).1 else s.readVReg128 j := by
  rw [effect_4e6fd7cd,read_advance,read_flags,read_write]

private theorem effect_0e6169ad (s : Arm64.State) : execWords [0x0e6169ad] s = ((s.writeVReg128 13 ((simdFpCvt64 false true 0 (s.readVReg128 13)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 13) (s.readVReg128 13)).2)).advancePC := by rfl
private theorem read_0e6169ad (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e6169ad] s).readVReg128 j = if j=13 then (simdFpCvt64 false true 0 (s.readVReg128 13)).1 else s.readVReg128 j := by
  rw [effect_0e6169ad,read_advance,read_flags,read_write]

private theorem effect_0e61694a (s : Arm64.State) : execWords [0x0e61694a] s = ((s.writeVReg128 10 ((simdFpCvt64 false true 0 (s.readVReg128 10)).1)).orFpsr ((simdFpCvt64 false true (s.readVReg128 10) (s.readVReg128 10)).2)).advancePC := by rfl
private theorem read_0e61694a (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e61694a] s).readVReg128 j = if j=10 then (simdFpCvt64 false true 0 (s.readVReg128 10)).1 else s.readVReg128 j := by
  rw [effect_0e61694a,read_advance,read_flags,read_write]

private theorem effect_0e61796b (s : Arm64.State) : execWords [0x0e61796b] s = ((s.writeVReg128 11 ((simdFpCvt64 false false 0 (s.readVReg128 11)).1)).orFpsr ((simdFpCvt64 false false (s.readVReg128 11) (s.readVReg128 11)).2)).advancePC := by rfl
private theorem read_0e61796b (s : Arm64.State) (j : BitVec 5) :
    (execWords [0x0e61796b] s).readVReg128 j = if j=11 then (simdFpCvt64 false false 0 (s.readVReg128 11)).1 else s.readVReg128 j := by
  rw [effect_0e61796b,read_advance,read_flags,read_write]

/-- First actual vector arithmetic slice, after the input load and before the
stack load of the two translation constants. -/
def vectorDotPrefixWords := (standardVectorWords.drop 3).take 10

theorem vector_dot_prefix (s : Arm64.State) :
    let t := execWords vectorDotPrefixWords s
    let X := s.readVReg128 13
    let Y := s.readVReg128 31
    let D := widen (s.readVReg128 14)
    t.readVReg128 14 = D ∧
    t.readVReg128 9 = fmla (fmla (fmla 0 X (s.readVReg128 21)) Y (s.readVReg128 22)) D (s.readVReg128 23) ∧
    t.readVReg128 15 = fmla 0 X (s.readVReg128 1) ∧
    t.readVReg128 10 = fmla 0 X (s.readVReg128 5) ∧ t.readVReg128 11 = 0 := by
  simp (config := {decide := true}) only [vectorDotPrefixWords,standardVectorWords,List.drop,List.take,exec_cons,
    read_6f00e40f, read_6f00e40a, read_6f00e40b, read_0e6179ce, read_6f00e409, read_4fd511a9, read_4fc111af, read_4fd613e9, read_4fd711c9, read_4fc511aa, fmla,widen,ite_true,ite_false]

/-- Second actual vector arithmetic slice, after the stack load of W/Z
translation constants and before the minimum comparison. X/Y are narrowed;
Z is narrowed then widened, and V9 holds the binary64 reciprocal. -/
def vectorDotSuffixWords := (standardVectorWords.drop 14).take 17

theorem vector_dot_suffix (s : Arm64.State) :
    let t := execWords vectorDotSuffixWords s
    let X := s.readVReg128 13
    let Y := s.readVReg128 31
    let D := s.readVReg128 14
    t.readVReg128 9 = divide 0x3ff00000000000003ff0000000000000 (add (s.readVReg128 27) (s.readVReg128 9)) ∧
    t.readVReg128 13 = narrow (add (s.readVReg128 30) (fmla (fmla (s.readVReg128 15) Y (s.readVReg128 2)) D (s.readVReg128 3))) ∧
    t.readVReg128 10 = narrow (add (s.readVReg128 29) (fmla (fmla (s.readVReg128 10) Y (s.readVReg128 6)) D (s.readVReg128 7))) ∧
    t.readVReg128 11 = widen (narrow (add (s.readVReg128 26) (fmla (fmla (fmla (s.readVReg128 11) X (s.readVReg128 17)) Y (s.readVReg128 18)) D (s.readVReg128 19)))) := by
  simp (config := {decide := true}) only [vectorDotSuffixWords,standardVectorWords,List.drop,List.take,exec_cons,
    read_4e69d769, read_4fc213ef, read_4fd111ab, read_6f03f60d, read_4fd213eb, read_6e69fda9, read_4fc613ea, read_4fd311cb, read_4e6bd74b, read_4fc711ca, read_4e6ad7aa, read_0e61696b, read_4fc311cf, read_4e6fd7cd, read_0e6169ad, read_0e61694a, read_0e61796b, fmla,add,divide,narrow,widen,ite_true,ite_false]

/-- The actual stack load at the arithmetic cut. The stack pair contains
broadcast Q[3,3] and Q[2,3] for the W and Z dots. -/
def vectorTranslationWords := (standardVectorWords.drop 13).take 1

theorem vector_translation_load (s : Arm64.State)
    (halign : checkAddrSPAligned s (.Offset .sp 160#64) = true)
    (ha : s.mem.canRead (s.sp+160#64) 16 = true) (hb : s.mem.canRead (s.sp+176#64) 16 = true) :
    execWords vectorTranslationWords s =
      ((s.writeVReg128 27 (s.mem.read128 (s.sp+160#64))).writeVReg128 26 (s.mem.read128 (s.sp+176#64))).advancePC := by
  change (if !checkAddrSPAligned s (.Offset .sp 160#64) then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+160#64) 16 && s.mem.canRead (s.sp+160#64+16#64) 16) then
    s.setStatus (.Exception "permission fault") else
    ((s.writeVReg128 27 (s.mem.read128 (s.sp+160#64))).writeVReg128 26 (s.mem.read128 (s.sp+160#64+16#64))).advancePC) = _
  simp only [halign,Bool.not_true,Bool.false_eq_true,ite_false]
  rw [BitVec.add_assoc]
  change (if !(s.mem.canRead (s.sp+160#64) 16 && s.mem.canRead (s.sp+176#64) 16) then _ else _) = _
  simp only [ha,hb,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

def dotPrefixPairs : List (BitVec 32 × BitVec 5) := [
  (0x6f00e40f,15), (0x6f00e40a,10), (0x6f00e40b,11), (0x0e6179ce,14), (0x6f00e409,9), (0x4fd511a9,9), (0x4fc111af,15), (0x4fd613e9,9), (0x4fd711c9,9), (0x4fc511aa,10)]

theorem dotPrefixFrame (s : Arm64.State) : RegisterFrame s (execWords vectorDotPrefixWords s) (dotPrefixPairs.map Prod.snd) 40 := by
  have H := register_frame_seq dotPrefixPairs s (by
    intro w hw a
    simp only [dotPrefixPairs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [effect_6f00e40f]; exact register_write_frame_no_flags _ _ _
    · rw [effect_6f00e40a]; exact register_write_frame_no_flags _ _ _
    · rw [effect_6f00e40b]; exact register_write_frame_no_flags _ _ _
    · rw [effect_0e6179ce]; exact register_write_frame _ _ _ _
    · rw [effect_6f00e409]; exact register_write_frame_no_flags _ _ _
    · rw [effect_4fd511a9]; exact register_write_frame _ _ _ _
    · rw [effect_4fc111af]; exact register_write_frame _ _ _ _
    · rw [effect_4fd613e9]; exact register_write_frame _ _ _ _
    · rw [effect_4fd711c9]; exact register_write_frame _ _ _ _
    · rw [effect_4fc511aa]; exact register_write_frame _ _ _ _
    )
  rw [show dotPrefixPairs.map Prod.fst = vectorDotPrefixWords by decide] at H
  exact H

def dotSuffixPairs : List (BitVec 32 × BitVec 5) := [
  (0x4e69d769,9), (0x4fc213ef,15), (0x4fd111ab,11), (0x6f03f60d,13), (0x4fd213eb,11), (0x6e69fda9,9), (0x4fc613ea,10), (0x4fd311cb,11), (0x4e6bd74b,11), (0x4fc711ca,10), (0x4e6ad7aa,10), (0x0e61696b,11), (0x4fc311cf,15), (0x4e6fd7cd,13), (0x0e6169ad,13), (0x0e61694a,10), (0x0e61796b,11)]

theorem dotSuffixFrame (s : Arm64.State) : RegisterFrame s (execWords vectorDotSuffixWords s) (dotSuffixPairs.map Prod.snd) 68 := by
  have H := register_frame_seq dotSuffixPairs s (by
    intro w hw a
    simp only [dotSuffixPairs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [effect_4e69d769]; exact register_write_frame _ _ _ _
    · rw [effect_4fc213ef]; exact register_write_frame _ _ _ _
    · rw [effect_4fd111ab]; exact register_write_frame _ _ _ _
    · rw [effect_6f03f60d]; exact register_write_frame_no_flags _ _ _
    · rw [effect_4fd213eb]; exact register_write_frame _ _ _ _
    · rw [effect_6e69fda9]; exact register_write_frame _ _ _ _
    · rw [effect_4fc613ea]; exact register_write_frame _ _ _ _
    · rw [effect_4fd311cb]; exact register_write_frame _ _ _ _
    · rw [effect_4e6bd74b]; exact register_write_frame _ _ _ _
    · rw [effect_4fc711ca]; exact register_write_frame _ _ _ _
    · rw [effect_4e6ad7aa]; exact register_write_frame _ _ _ _
    · rw [effect_0e61696b]; exact register_write_frame _ _ _ _
    · rw [effect_4fc311cf]; exact register_write_frame _ _ _ _
    · rw [effect_4e6fd7cd]; exact register_write_frame _ _ _ _
    · rw [effect_0e6169ad]; exact register_write_frame _ _ _ _
    · rw [effect_0e61694a]; exact register_write_frame _ _ _ _
    · rw [effect_0e61796b]; exact register_write_frame _ _ _ _
    )
  rw [show dotSuffixPairs.map Prod.fst = vectorDotSuffixWords by decide] at H
  exact H

end StereoApprox.Canonical
