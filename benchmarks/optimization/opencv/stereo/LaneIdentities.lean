import Std.Tactic.BVDecide

/- Lane-level arithmetic facts for proposed NEON edits.
   These theorems do not model the instruction encodings, register liveness,
   memory, or the FPSR. -/
namespace Stereo

theorem btShift0 (x : BitVec 8) :
    (x >>> 0).zeroExtend 16 = (x.zeroExtend 16) >>> 0 := by bv_decide

theorem btShift2 (x : BitVec 8) :
    (x >>> 2).zeroExtend 16 = (x.zeroExtend 16) >>> 2 := by bv_decide

def clamp16 (x : BitVec 17) : BitVec 16 :=
  if x.slt (-32768 : BitVec 17) then 0x8000
  else if (32767 : BitVec 17).slt x then 0x7fff
  else x.truncate 16

def satSub (x y : BitVec 16) : BitVec 16 :=
  clamp16 (x.signExtend 17 - y.signExtend 17)

def satAdd (x y : BitVec 16) : BitVec 16 :=
  clamp16 (x.signExtend 17 + y.signExtend 17)

-- The old index and current disparity-block index are nonnegative signed
-- 16-bit values. A true equality mask selects the newer index even on ties.
theorem selectIndex (old current : BitVec 16) (equal : Bool)
    (hold : old < 0x8000) (hcurrent : current < 0x8000) :
    satAdd old (if equal then satSub current old else 0) =
      (if equal then current else old) := by
  unfold satAdd satSub clamp16
  bv_decide

-- Short StereoBM: preFilterCap <= 31, SADWindowSize <= 21. The
-- prefiltered bytes differ by at most 62, and horizontal SAD <= 21*62.
def satUAdd (x y : BitVec 16) : BitVec 16 :=
  let sum := x.zeroExtend 17 + y.zeroExtend 17
  if (65535 : BitVec 17) < sum then 0xffff else sum.truncate 16

theorem bmShortDelta (h : BitVec 16) (incoming outgoing : BitVec 8)
    (hh : h ≤ 1302) (hi : incoming ≤ 62) (ho : outgoing ≤ 62) :
    satSub (satUAdd h (incoming.zeroExtend 16)) (outgoing.signExtend 16) =
      h + (incoming.zeroExtend 16 - outgoing.zeroExtend 16) := by
  unfold satSub satUAdd clamp16
  bv_decide

end Stereo
