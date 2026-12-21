import CanonicalConvertVectorControl
import CanonicalConvertScalarLoop
import CanonicalCallerWVectorLoop

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel NoCompiler.ISA.AArch64.Typed StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- A final overlapping block may rewrite an already exact prefix. The new
coverage includes every word through its end, with no gap or out-of-row
write. The result depends on the exact byte frame and output words. -/
theorem convert_block_extend (s t : Arm64.State) (base : BitVec 64)
    (width covered start : Nat) (ref : Nat → BitVec 32)
    (hstart : start≤covered) (hend : start+8≤width) (hsize : 4*width<2^64)
    (old : ∀ j<covered, s.mem.read32 (base+BitVec.ofNat 64 (4*j))=ref j)
    (new : ∀ j<8, t.mem.read32 (base+BitVec.ofNat 64 (4*start)+BitVec.ofNat 64 (4*j))=ref (start+j))
    (frame : ∀ p, 32≤(p-(base+BitVec.ofNat 64 (4*start))).toNat → t.mem.read8 p=s.mem.read8 p) :
    (∀ j<start+8, t.mem.read32 (base+BitVec.ofNat 64 (4*j))=ref j) ∧
    (∀ p, 4*width≤(p-base).toNat → t.mem.read8 p=s.mem.read8 p) := by
  constructor
  · intro j hj
    by_cases h : j<start
    · have H : t.mem.read32 (base+BitVec.ofNat 64 (4*j))=s.mem.read32 (base+BitVec.ofNat 64 (4*j)) := by
        apply read32_preserved
        intro k hk
        apply frame
        have E : base+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 k-(base+BitVec.ofNat 64 (4*start))=
          BitVec.ofNat 64 (4*j+k)-BitVec.ofNat 64 (4*start) := by rw [BitVec.ofNat_add]; bv_omega
        rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show 4*j+k<2^64 by omega),Nat.mod_eq_of_lt (show 4*start<2^64 by omega)]
        omega
      exact H.trans (old j (by omega))
    · have E : base+BitVec.ofNat 64 (4*j)=base+BitVec.ofNat 64 (4*start)+BitVec.ofNat 64 (4*(j-start)) := by
        rw [add_offsets,show 4*start+4*(j-start)=4*j by omega]
      rw [E,new (j-start) (by omega),show start+(j-start)=j by omega]
  · intro p hp
    apply frame
    have E : p-(base+BitVec.ofNat 64 (4*start))=(p-base)-BitVec.ofNat 64 (4*start) := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4*start<2^64 by omega)]
    have := (p-base).isLt
    omega

#print axioms convert_block_extend

end StereoApprox.Canonical
