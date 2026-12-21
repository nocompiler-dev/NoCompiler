import CanonicalCallerYFetch
import CanonicalCallerMode

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def callerYModeEntry (s : State) : State :=
  execWords callerModeWords (execWords callerYSetupWords s)

def callerRowOutput (s : State) : BitVec 64 :=
  s.mem.read64 (s.sp+104#64)+s.mem.read64 (s.sp+96#64)*s.regs.read 28

theorem caller_y_mode_exact (s : State) (height : Fin 2593) (row : Fin 2592)
    (pc : s.pc=0x1028cd0) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+96#64) 8=true)
    (h1 : s.mem.canRead (s.sp+104#64) 8=true)
    (w0 : s.mem.canWrite (s.sp+88#64) 8=true)
    (w1 : s.mem.canWrite (s.sp+128#64) 16=true)
    (hy : (s.regs.read 28).truncate 32=BitVec.ofNat 32 row.val)
    (hh : (s.regs.read 8).truncate 32= -BitVec.ofNat 32 height.val)
    (hc : s.readVReg32 8=0x3f000000#32)
    (mode : (s.regs.read 26).truncate 32=0#32) :
    let t := callerYModeEntry s
    t.pc=0x1028d28 ∧ t.status=s.status ∧ t.sp=s.sp ∧
    t.regs.read 2=callerRowOutput s ∧ t.readVReg32 0=axis32 height.val row.val ∧
    t.mem.read64 (s.sp+88#64)=callerRowOutput s ∧
    (t.mem.read128 (s.sp+128#64)).truncate 32=axis32 height.val row.val ∧
    (∀ r : BitVec 5, r≠2 → r≠9 → r≠10 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠0 → r≠1 → t.readVReg128 r=s.readVReg128 r) ∧
    (∀ p, 8≤(p-(s.sp+88#64)).toNat → 16≤(p-(s.sp+128#64)).toNat →
      t.mem.read8 p=s.mem.read8 p) := by
  let a := execWords callerYSetupWords s
  let t := callerYModeEntry s
  have Y := caller_y_setup s height row pc ha h0 h1 hy hh hc
  obtain ⟨ay,ao,am,ar,ap⟩ := Y
  have L := caller_y_setup_liveouts s ha h0 h1
  obtain ⟨asp,ag,av⟩ := L
  have aa : a.spAligned=true := by unfold State.spAligned; rw [asp]; exact ha
  have aw0 : a.mem.canWrite (a.sp+88#64) 8=true := by rw [am,asp]; exact w0
  have aw1 : a.mem.canWrite (a.sp+128#64) 16=true := by rw [am,asp]; exact w1
  have md : (a.regs.read 26).truncate 32=0#32 := by rw [ag 26 (by decide) (by decide) (by decide)]; exact mode
  have M := caller_fp64_mode a ap md aa aw0 aw1
  obtain ⟨tp,tm,tg,tv,tsp,tr⟩ := M
  change t.mem=callerModeMemory a at tm
  change t.regs=a.regs at tg
  change t.vregs=a.vregs at tv
  have O : a.regs.read 2=callerRowOutput s := ao
  have TY : t.readVReg32 0=axis32 height.val row.val := by
    change (t.vregs.read 0).truncate 32=_
    rw [tv]
    exact ay
  have R := callerModeMemory_read a
  refine ⟨tp,tr.trans ar,tsp.trans asp,?_,TY,?_,?_,?_,?_,?_⟩
  · change t.regs.read 2=_
    rw [tg]; exact O
  · change t.mem.read64 (s.sp+88#64)=_
    rw [← asp,tm,R.1]; exact O
  · change (t.mem.read128 (s.sp+128#64)).truncate 32=_
    rw [← asp,tm,R.2]; exact ay
  · intro r r2 r9 r10
    change t.regs.read r=_
    rw [tg]; exact ag r r2 r9 r10
  · intro r r0 r1
    change t.vregs.read r=_
    rw [tv]; exact av r r0 r1
  · intro p h0 h1
    change t.mem.read8 p=_
    rw [tm,callerModeMemory_frame a p (by rw [asp]; exact h0) (by rw [asp]; exact h1),am]

#print axioms caller_y_mode_exact
end StereoApprox.Canonical
