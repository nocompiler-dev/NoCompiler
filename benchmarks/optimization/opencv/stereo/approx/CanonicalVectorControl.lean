import CanonicalVectorMachine
import RowProgress

namespace StereoApprox.Canonical
open Arm64 NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def standardVectorControl := standardVectorWords.drop 50

def nextIndices (v : BitVec 128) : BitVec 128 := zipSimdLanes false 32 v 0x0000000200000002 (fun a b => a+b)

private theorem advance_indices (s : Arm64.State) (h : s.readVReg128 10 = 0x0000000200000002) :
    execWords [0x0eaa858c] s = (s.writeVReg128 12 (nextIndices (s.readVReg128 12))).advancePC := by
  change (s.writeVReg128 12 (zipSimdLanes false 32 (s.readVReg128 12) (s.readVReg128 10) (fun a b => a+b))).advancePC = _
  rw [h]; rfl

private theorem vector_counted (s : Arm64.State) : execWords [0xf100098c,0x54fff981] s = countedResult s 12 2 (-208#64) := by
  change exec (.bCond .NE (-208#64)) (exec (.addSubImm .W64 .SUBS (.gpr 12) (.gpr 12) 2 false) s) = _
  exact counted_effect s 12 2 (-208#64) (by decide)

/-- The measured vector control adds two to each column index, subtracts two
from the remaining counter, and follows the back edge or exits exactly. -/
theorem vector_control_effect (s : Arm64.State) (h : s.readVReg128 10 = 0x0000000200000002) :
    let t := execWords standardVectorControl s
    t.regs = s.regs.write 12 (s.regs.read 12-2#64) ∧
    t.readVReg128 12 = nextIndices (s.readVReg128 12) ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = if s.regs.read 12 = 2#64 then s.pc+12#64 else s.pc+(-200#64) := by
  dsimp only
  rw [show standardVectorControl = [0x0eaa858c,0xf100098c,0x54fff981] by decide,exec_cons,advance_indices s h,vector_counted]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  change (if s.regs.read 12 = 2#64 then s.pc+4#64+8#64 else s.pc+4#64+4#64+(-208#64)) = _
  split <;> bv_omega

theorem next_indices_lane (v : BitVec 128) (i : Nat) (hi : i<2) : lane32 (nextIndices v) i = lane32 v i+2#32 := by
  have h : i=0 ∨ i=1 := by omega
  have H : lane32 (0x0000000200000002 : BitVec 128) i = 2#32 := by rcases h with rfl|rfl <;> decide
  unfold nextIndices lane32 at *
  rw [getSimdLane_trunc32,laneN_zip (by decide),ite_eq_left (show i < (if false then 128 else 64)/32 from hi)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_add]
  have hA := congrArg BitVec.toNat H
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat] at hA
  rw [← hA]
  omega

/-- The complete actual standard two-pixel iteration, including its exit. -/
theorem vector_iteration_pixel (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m)
    (hx : x.val+1 < width.val) (hp : s.pc = 0x15838c#64) :
    let t := execWords standardVectorWords s
    (∀ i < 2, ∀ c < 3,
      let p := standardPixel width.val height.val (x.val+i) y.val (BitVec.ofNat 16 (src (x.val+i)).val) (BitVec.ofNat 16 m.val)
      t.mem.read32 (s.regs.read 11+BitVec.ofNat 64 (12*i+4*c)) = if c=0 then p.1 else if c=1 then p.2.1 else p.2.2) ∧
    t.regs = ((s.regs.write 10 (s.regs.read 10+8#64)).write 11 (s.regs.read 11+24#64)).write 12 (s.regs.read 12-2#64) ∧
    t.status = s.status ∧ t.pc = (if s.regs.read 12=2#64 then 0x158460#64 else 0x15838c#64) ∧
    (∀ i<2, lane32 (t.readVReg128 12) i = lane32 (s.readVReg128 12) i+2#32) ∧
    (∀ p, 24 ≤ (p-s.regs.read 11).toNat → t.mem.read8 p = s.mem.read8 p) := by
  let b := execWords standardVectorBlock s
  let t := execWords standardVectorControl b
  have B := standard_vector_block_pixel s width height x y src m h hx
  have C := vector_control_effect b B.2.2.2.2.1
  have E : execWords standardVectorWords s = t := by
    rw [show standardVectorWords = standardVectorBlock ++ standardVectorControl by decide,exec_append]
  dsimp only
  rw [E]
  have rb : b.regs.read 12 = s.regs.read 12 := by rw [B.2.1]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi c hc; rw [C.2.2.1]; exact B.1 i hi c hc
  · rw [C.1,rb,B.2.1]
  · exact C.2.2.2.1.trans B.2.2.1
  · rw [C.2.2.2.2,rb,B.2.2.2.1,hp]; rfl
  · intro i hi; rw [C.2.1,B.2.2.2.2.2.1,next_indices_lane _ i hi]
  · intro p hp; rw [C.2.2.1]; exact B.2.2.2.2.2.2 p hp

theorem vector_control_live (s : Arm64.State) (h : s.readVReg128 10=0x0000000200000002)
    (r : BitVec 5) (hr : r≠12) :
    (execWords standardVectorControl s).readVReg128 r=s.readVReg128 r := by
  rw [show standardVectorControl=[0x0eaa858c,0xf100098c,0x54fff981] by decide,
    exec_cons,advance_indices s h,vector_counted]
  change (if r=12 then _ else s.readVReg128 r)=_
  rw [ite_eq_right hr]

theorem vector_iteration_mono (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m)
    (hx : x.val+1<width.val) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords standardVectorWords s).mem := by
  let b := execWords standardVectorBlock s
  have B := standard_vector_block_pixel s width height x y src m h hx
  have C := vector_control_effect b B.2.2.2.2.1
  rw [show standardVectorWords=standardVectorBlock++standardVectorControl by decide,exec_append,C.2.2.1]
  exact standard_vector_block_mono s width height x y src m h

theorem vector_iteration_live (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m)
    (hx : x.val+1<width.val) (r : BitVec 5)
    (hr : r.toNat<9 ∨ (16≤r.toNat ∧ r.toNat≤25) ∨ 29≤r.toNat) :
    (execWords standardVectorWords s).readVReg128 r=s.readVReg128 r := by
  let b := execWords standardVectorBlock s
  have B := standard_vector_block_pixel s width height x y src m h hx
  have h12 : r≠12 := by intro e; subst r; contradiction
  rw [show standardVectorWords=standardVectorBlock++standardVectorControl by decide,exec_append]
  exact (vector_control_live b B.2.2.2.2.1 r h12).trans
    (standard_vector_block_live s width height x y src m h r hr)

theorem vector_iteration_sp (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m)
    (hx : x.val+1<width.val) : (execWords standardVectorWords s).sp=s.sp := by
  let b := execWords standardVectorBlock s
  have B := standard_vector_block_pixel s width height x y src m h hx
  rw [show standardVectorWords=standardVectorBlock++standardVectorControl by decide,exec_append,
    show standardVectorControl=[0x0eaa858c,0xf100098c,0x54fff981] by decide,
    exec_cons,advance_indices b B.2.2.2.2.1,vector_counted]
  change b.sp=s.sp
  exact standard_vector_block_sp s width height x y src m h

end StereoApprox.Canonical
