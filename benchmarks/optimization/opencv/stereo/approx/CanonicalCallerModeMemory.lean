import CanonicalCallerELF
import NoCompiler.ISA.AArch64.Rel.VecMem

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 1000000

def callerModeMemory (s : State) : Memory :=
  (s.mem.write64 (s.sp+88#64) (s.regs.read 2)).write128 (s.sp+128#64) (s.readVReg128 0)

theorem callerModeMemory_read (s : State) :
    (callerModeMemory s).read64 (s.sp+88#64)=s.regs.read 2 ∧
    (callerModeMemory s).read128 (s.sp+128#64)=s.readVReg128 0 := by
  constructor <;> apply BitVec.eq_of_toNat_eq
  · unfold callerModeMemory
    rw [← readLE_view8,view_write128,NoCompiler.Rel.readLE_writeLE_out,
      view_write64,NoCompiler.readLE_writeLE_same _ _ _ (by decide)]
    · exact Nat.mod_eq_of_lt (s.regs.read 2).isLt
    · intro i hi
      have I : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases I with I|I|I|I|I|I|I|I <;> rw [I] <;> bv_omega
  · unfold callerModeMemory
    rw [read128_readLE,view_write128,NoCompiler.readLE_writeLE_same _ _ _ (by decide)]
    exact Nat.mod_eq_of_lt (s.readVReg128 0).isLt

theorem callerModeMemory_frame (s : State) (p : BitVec 64)
    (h0 : 8≤(p-(s.sp+88#64)).toNat) (h1 : 16≤(p-(s.sp+128#64)).toNat) :
    (callerModeMemory s).read8 p=s.mem.read8 p := by
  change view (callerModeMemory s) p=view s.mem p
  unfold callerModeMemory
  rw [view_write128,view_write64,NoCompiler.writeLE_other,NoCompiler.writeLE_other]
  · exact h0
  · exact h1

#print axioms callerModeMemory_read
#print axioms callerModeMemory_frame
end StereoApprox.Canonical
