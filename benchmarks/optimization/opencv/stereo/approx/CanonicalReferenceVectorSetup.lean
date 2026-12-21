import CanonicalVectorRun

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row NoCompiler NoCompiler.ISA.AArch64.Rel
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000


/-- Decoded DUP of the low FP64 lane into both vector lanes. -/
theorem reference_dup64 (s : Arm64.State) (w : BitVec 32) (src dst : BitVec 5)
    (hd : Arm64.decode w=some (.simdInsDup true false 8 0 src dst)) :
    execWords [w] s=(s.writeVReg128 dst (broadcast64 (s.readVReg64 src))).advancePC := by
  unfold execWords
  simp only [List.foldl_cons,List.foldl_nil,hd]
  change (s.writeVReg128 dst (mapSimdLanes true 64 0#128
    (fun _ => getSimdLane (s.readVReg128 src) 64 0))).advancePC=_
  have E (v : BitVec 128) : getSimdLane v 64 0 =
      (v.truncate 64).zeroExtend 128 &&& ((1#128 <<< 64)-1#128) := by
    unfold getSimdLane
    bv_decide
  unfold broadcast64 State.readVReg64
  rw [E]

/-- Actual pair of canonical Q broadcasts before their stack store. -/
theorem reference_vector_broadcast_pair (s : Arm64.State) :
    let t := execWords (standardVectorEntryWords.take 2) s
    t.readVReg128 26=broadcast64 (s.readVReg64 24) ∧
    t.readVReg128 27=broadcast64 (s.readVReg64 20) ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.pc=s.pc+8#64 := by
  dsimp only
  rw [show standardVectorEntryWords.take 2=[0x4e08069b,0x4e08071a] by decide,
    exec_cons,reference_dup64 s _ 20 27 (by decide),reference_dup64 _ _ 24 26 (by decide)]
  simp [broadcast64,State.writeVReg128,State.readVReg128,State.readVReg64,
    State.advancePC,VRegFile.write,VRegFile.read,BitVec.add_assoc]

/-- Measured pair of 128-bit stack stores for Q[3,3] and Q[2,3]. -/
theorem reference_vector_store_pair (s : Arm64.State)
    (ha : s.spAligned=true) (h0 : s.mem.canWrite (s.sp+160#64) 16=true)
    (h1 : s.mem.canWrite (s.sp+176#64) 16=true) :
    execWords [0xad056ffa] s =
      (s.setMem ((s.mem.write128 (s.sp+160#64) (s.readVReg128 26)).write128
        (s.sp+176#64) (s.readVReg128 27))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canWrite (s.sp+160#64) 16 && s.mem.canWrite (s.sp+160#64+16#64) 16) then
      s.setStatus (.Exception "permission fault") else
      (s.setMem ((s.mem.write128 (s.sp+160#64) (s.readVReg128 26)).write128
        (s.sp+160#64+16#64) (s.readVReg128 27))).advancePC)=_
  rw [BitVec.add_assoc]
  simp only [ha,h0,show 160#64+16#64=176#64 by decide,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]

theorem reference_vector_store_minimum (s : Arm64.State)
    (ha : s.spAligned=true) (hr : s.mem.canWrite (s.sp+144#64) 16=true) :
    execWords [0x3d8027fa] s =
      (s.setMem (s.mem.write128 (s.sp+144#64) (s.readVReg128 26))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canWrite (s.sp+144#64) 16) then s.setStatus (.Exception "permission fault") else
    (s.setMem (s.mem.write128 (s.sp+144#64) (s.readVReg128 26))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

theorem reference_vector_load_count (s : Arm64.State)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+96#64) 8=true) :
    execWords [0xf94033ec] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (s.sp+96#64))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+96#64) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 12) (s.mem.read64 (s.sp+96#64))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

theorem reference_vector_load_indices (s : Arm64.State)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+64#64) 8=true) :
    execWords [0xfd4023ec] s =
      (s.writeVReg64 12 (s.mem.read64 (s.sp+64#64))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+64#64) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg64 12 (s.mem.read64 (s.sp+64#64))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

theorem reference_vector_source (s : Arm64.State) :
    execWords [0xaa0903ea] s=(s.writeReg64 (.gpr 10) (s.regs.read 9)).advancePC := by
  change (s.writeReg64 (.gpr 10) (0#64 ||| shiftVal .W64 (s.regs.read 9) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

theorem reference_vector_output (s : Arm64.State) :
    execWords [0xaa1b03eb] s=(s.writeReg64 (.gpr 11) (s.regs.read 27)).advancePC := by
  change (s.writeReg64 (.gpr 11) (0#64 ||| shiftVal .W64 (s.regs.read 27) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

private theorem reference_write128_mono (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    NoCompiler.ISA.AArch64.Typed.MemMono m (m.write128 a v) :=
  (NoCompiler.ISA.AArch64.Typed.memMono_writeSized m .X64 a (v.extractLsb' 0 64)).trans
    (NoCompiler.ISA.AArch64.Typed.memMono_writeSized _ .X64 _ _)

/-- Explicit state after the three measured broadcast stores. -/
def referenceVectorStack (s : Arm64.State) : Memory :=
  ((s.mem.write128 (s.sp+160#64) (broadcast64 (s.readVReg64 24))).write128
    (s.sp+176#64) (broadcast64 (s.readVReg64 20))).write128
    (s.sp+144#64) (broadcast64 (s.readVReg64 25))

theorem reference_vector_stack_mono (s : Arm64.State) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (referenceVectorStack s) :=
  (reference_write128_mono _ _ _).trans ((reference_write128_mono _ _ _).trans
    (reference_write128_mono _ _ _))

/-- The measured 12-instruction initialization, with the stack writes and
the actual loaded counter/index values explicit in the resulting state. -/
def referenceVectorEntryModel (s : Arm64.State) : Arm64.State :=
  let a := (s.writeVReg128 27 (broadcast64 (s.readVReg64 20))).advancePC
  let b := (a.writeVReg128 26 (broadcast64 (s.readVReg64 24))).advancePC
  let c := (b.setMem ((s.mem.write128 (s.sp+160#64) (broadcast64 (s.readVReg64 24))).write128
    (s.sp+176#64) (broadcast64 (s.readVReg64 20)))).advancePC
  let d := (c.writeReg64 (.gpr 10) (s.regs.read 9)).advancePC
  let e := (d.writeVReg128 26 (broadcast64 (s.readVReg64 25))).advancePC
  let f := (e.setMem (referenceVectorStack s)).advancePC
  let g := (f.writeVReg128 29 (broadcast64 (s.readVReg64 16))).advancePC
  let h := (g.writeReg64 (.gpr 11) (s.regs.read 27)).advancePC
  let i := (h.writeVReg128 30 (broadcast64 (s.readVReg64 4))).advancePC
  let j := (i.writeVReg128 31 (broadcast64 (s.readVReg64 0))).advancePC
  let k := (j.writeReg64 (.gpr 12) ((referenceVectorStack s).read64 (s.sp+96#64))).advancePC
  (k.writeVReg64 12 ((referenceVectorStack s).read64 (s.sp+64#64))).advancePC

theorem reference_vector_entry_effect (s : Arm64.State) (ha : s.spAligned=true)
    (w0 : s.mem.canWrite (s.sp+160#64) 16=true)
    (w1 : s.mem.canWrite (s.sp+176#64) 16=true)
    (w2 : s.mem.canWrite (s.sp+144#64) 16=true)
    (r0 : s.mem.canRead (s.sp+96#64) 8=true)
    (r1 : s.mem.canRead (s.sp+64#64) 8=true) :
    execWords standardVectorEntryWords s=referenceVectorEntryModel s := by
  let a := (s.writeVReg128 27 (broadcast64 (s.readVReg64 20))).advancePC
  let b := (a.writeVReg128 26 (broadcast64 (s.readVReg64 24))).advancePC
  let m := (s.mem.write128 (s.sp+160#64) (broadcast64 (s.readVReg64 24))).write128
    (s.sp+176#64) (broadcast64 (s.readVReg64 20))
  let c := (b.setMem m).advancePC
  let d := (c.writeReg64 (.gpr 10) (s.regs.read 9)).advancePC
  let e := (d.writeVReg128 26 (broadcast64 (s.readVReg64 25))).advancePC
  let f := (e.setMem (referenceVectorStack s)).advancePC
  let g := (f.writeVReg128 29 (broadcast64 (s.readVReg64 16))).advancePC
  let h := (g.writeReg64 (.gpr 11) (s.regs.read 27)).advancePC
  let i := (h.writeVReg128 30 (broadcast64 (s.readVReg64 4))).advancePC
  let j := (i.writeVReg128 31 (broadcast64 (s.readVReg64 0))).advancePC
  let k := (j.writeReg64 (.gpr 12) ((referenceVectorStack s).read64 (s.sp+96#64))).advancePC
  have A : execWords [0x4e08069b] s=a := reference_dup64 s _ 20 27 (by decide)
  have B : execWords [0x4e08071a] a=b := by rw [reference_dup64 a _ 24 26 (by decide)]; rfl
  have C : execWords [0xad056ffa] b=c := by
    rw [reference_vector_store_pair b ha w0 w1]
    rfl
  have D : execWords [0xaa0903ea] c=d := by rw [reference_vector_source]; rfl
  have E : execWords [0x4e08073a] d=e := by rw [reference_dup64 d _ 25 26 (by decide)]; rfl
  have M : NoCompiler.ISA.AArch64.Typed.MemMono s.mem m :=
    (reference_write128_mono _ _ _).trans (reference_write128_mono _ _ _)
  have W : e.mem.canWrite (e.sp+144#64) 16=true := by
    change m.canWrite (s.sp+144#64) 16=true
    rw [reference_mem_write_mono M]; exact w2
  have F : execWords [0x3d8027fa] e=f := by rw [reference_vector_store_minimum e ha W]; rfl
  have G : execWords [0x4e08061d] f=g := by rw [reference_dup64 f _ 16 29 (by decide)]; rfl
  have H : execWords [0xaa1b03eb] g=h := by rw [reference_vector_output]; rfl
  have I : execWords [0x4e08049e] h=i := by rw [reference_dup64 h _ 4 30 (by decide)]; rfl
  have J : execWords [0x4e08041f] i=j := by rw [reference_dup64 i _ 0 31 (by decide)]; rfl
  have R0 : j.mem.canRead (j.sp+96#64) 8=true :=
    reference_mem_read_mono (reference_vector_stack_mono s) _ _ r0
  have R1 : k.mem.canRead (k.sp+64#64) 8=true :=
    reference_mem_read_mono (reference_vector_stack_mono s) _ _ r1
  have K : execWords [0xf94033ec] j=k := by rw [reference_vector_load_count j ha R0]; rfl
  have L : execWords [0xfd4023ec] k=referenceVectorEntryModel s := by
    rw [reference_vector_load_indices k ha R1]; rfl
  rw [show standardVectorEntryWords=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,
    0x4e08073a,0x3d8027fa,0x4e08061d,0xaa1b03eb,0x4e08049e,0x4e08041f,
    0xf94033ec,0xfd4023ec] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,
    exec_cons,E,exec_cons,F,exec_cons,G,exec_cons,H,exec_cons,I,exec_cons,J,exec_cons,K,L]

/-- The intermediate pair of vector-entry scratch stores. -/
def referenceVectorPairStack (s : State) : Memory :=
  (s.mem.write128 (s.sp+160#64) (broadcast64 (s.readVReg64 24))).write128
    (s.sp+176#64) (broadcast64 (s.readVReg64 20))

theorem reference_vector_pair_stack_mono (s : State) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (referenceVectorPairStack s) :=
  (reference_write128_mono _ _ _).trans (reference_write128_mono _ _ _)

theorem reference_vector_entry_prefix_frame (s : State) (ha : s.spAligned=true)
    (w0 : s.mem.canWrite (s.sp+160#64) 16=true)
    (w1 : s.mem.canWrite (s.sp+176#64) 16=true)
    (w2 : s.mem.canWrite (s.sp+144#64) 16=true)
    (r0 : s.mem.canRead (s.sp+96#64) 8=true)
    (_r1 : s.mem.canRead (s.sp+64#64) 8=true) (j0 : Fin 12) :
    let t := execWords (standardVectorEntryWords.take j0.val) s
    (t.mem=s.mem ∨ t.mem=referenceVectorPairStack s ∨ t.mem=referenceVectorStack s) ∧
    t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j0.val) := by
  let a := (s.writeVReg128 27 (broadcast64 (s.readVReg64 20))).advancePC
  let b := (a.writeVReg128 26 (broadcast64 (s.readVReg64 24))).advancePC
  let m := (s.mem.write128 (s.sp+160#64) (broadcast64 (s.readVReg64 24))).write128
    (s.sp+176#64) (broadcast64 (s.readVReg64 20))
  let c := (b.setMem m).advancePC
  let d := (c.writeReg64 (.gpr 10) (s.regs.read 9)).advancePC
  let e := (d.writeVReg128 26 (broadcast64 (s.readVReg64 25))).advancePC
  let f := (e.setMem (referenceVectorStack s)).advancePC
  let g := (f.writeVReg128 29 (broadcast64 (s.readVReg64 16))).advancePC
  let h := (g.writeReg64 (.gpr 11) (s.regs.read 27)).advancePC
  let i := (h.writeVReg128 30 (broadcast64 (s.readVReg64 4))).advancePC
  let j := (i.writeVReg128 31 (broadcast64 (s.readVReg64 0))).advancePC
  let k := (j.writeReg64 (.gpr 12) ((referenceVectorStack s).read64 (s.sp+96#64))).advancePC
  have A : execWords [0x4e08069b] s=a := reference_dup64 s _ 20 27 (by decide)
  have B : execWords [0x4e08071a] a=b := by rw [reference_dup64 a _ 24 26 (by decide)]; rfl
  have C : execWords [0xad056ffa] b=c := by
    rw [reference_vector_store_pair b ha w0 w1]
    rfl
  have D : execWords [0xaa0903ea] c=d := by rw [reference_vector_source]; rfl
  have E : execWords [0x4e08073a] d=e := by rw [reference_dup64 d _ 25 26 (by decide)]; rfl
  have M : NoCompiler.ISA.AArch64.Typed.MemMono s.mem m :=
    (reference_write128_mono _ _ _).trans (reference_write128_mono _ _ _)
  have W : e.mem.canWrite (e.sp+144#64) 16=true := by
    change m.canWrite (s.sp+144#64) 16=true
    rw [reference_mem_write_mono M]; exact w2
  have F : execWords [0x3d8027fa] e=f := by rw [reference_vector_store_minimum e ha W]; rfl
  have G : execWords [0x4e08061d] f=g := by rw [reference_dup64 f _ 16 29 (by decide)]; rfl
  have H : execWords [0xaa1b03eb] g=h := by rw [reference_vector_output]; rfl
  have I : execWords [0x4e08049e] h=i := by rw [reference_dup64 h _ 4 30 (by decide)]; rfl
  have J : execWords [0x4e08041f] i=j := by rw [reference_dup64 i _ 0 31 (by decide)]; rfl
  have R0 : j.mem.canRead (j.sp+96#64) 8=true :=
    reference_mem_read_mono (reference_vector_stack_mono s) _ _ r0
  have K : execWords [0xf94033ec] j=k := by rw [reference_vector_load_count j ha R0]; rfl
  have N : j0.val=0 ∨ j0.val=1 ∨ j0.val=2 ∨ j0.val=3 ∨ j0.val=4 ∨ j0.val=5 ∨ j0.val=6 ∨ j0.val=7 ∨ j0.val=8 ∨ j0.val=9 ∨ j0.val=10 ∨ j0.val=11 := by omega
  rcases N with N|N|N|N|N|N|N|N|N|N|N|N
  all_goals dsimp only; rw [N]
  · refine ⟨Or.inl rfl,rfl,?_⟩
    change s.pc=_
    bv_omega
  · rw [show standardVectorEntryWords.take 1=[0x4e08069b] by decide,A]
    refine ⟨Or.inl rfl,rfl,?_⟩
    change s.pc+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 2=[0x4e08069b,0x4e08071a] by decide,exec_cons,A,B]
    refine ⟨Or.inl rfl,rfl,?_⟩
    change s.pc+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 3=[0x4e08069b,0x4e08071a,0xad056ffa] by decide,exec_cons,A,exec_cons,B,C]
    refine ⟨Or.inr (Or.inl rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 4=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea] by decide,exec_cons,A,exec_cons,B,exec_cons,C,D]
    refine ⟨Or.inr (Or.inl rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 5=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,E]
    refine ⟨Or.inr (Or.inl rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 6=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a,0x3d8027fa] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,F]
    refine ⟨Or.inr (Or.inr rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 7=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a,0x3d8027fa,0x4e08061d] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,G]
    refine ⟨Or.inr (Or.inr rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 8=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a,0x3d8027fa,0x4e08061d,0xaa1b03eb] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,exec_cons,G,H]
    refine ⟨Or.inr (Or.inr rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 9=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a,0x3d8027fa,0x4e08061d,0xaa1b03eb,0x4e08049e] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,exec_cons,G,exec_cons,H,I]
    refine ⟨Or.inr (Or.inr rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 10=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a,0x3d8027fa,0x4e08061d,0xaa1b03eb,0x4e08049e,0x4e08041f] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,exec_cons,G,exec_cons,H,exec_cons,I,J]
    refine ⟨Or.inr (Or.inr rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega
  · rw [show standardVectorEntryWords.take 11=[0x4e08069b,0x4e08071a,0xad056ffa,0xaa0903ea,0x4e08073a,0x3d8027fa,0x4e08061d,0xaa1b03eb,0x4e08049e,0x4e08041f,0xf94033ec] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,exec_cons,G,exec_cons,H,exec_cons,I,exec_cons,J,K]
    refine ⟨Or.inr (Or.inr rfl),rfl,?_⟩
    change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64+4#64=_
    bv_omega

private theorem readLE_view16 (m : Memory) (a : BitVec 64) :
    NoCompiler.readLE (view m) a 16=(m.read128 a).toNat := by
  simp only [Memory.read128,Memory.read64,toNat_app,NoCompiler.readLE,view,one64',
    BitVec.add_assoc,BitVec.reduceAdd,BitVec.add_zero]
  omega

private theorem reference_write128_read (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).read128 a=v := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view16,view_write128,NoCompiler.readLE_writeLE_same _ _ _ (by decide)]
  exact Nat.mod_eq_of_lt v.isLt

private theorem reference_write128_read_other (m : Memory) (a p : BitVec 64) (v : BitVec 128)
    (sep : ∀ i<16, 16≤(p+BitVec.ofNat 64 i-a).toNat) :
    (m.write128 a v).read128 p=m.read128 p := by
  apply BitVec.eq_of_toNat_eq
  rw [← readLE_view16,← readLE_view16,view_write128,NoCompiler.Rel.readLE_writeLE_out]
  exact sep

/-- The measured scratch stores preserve every byte outside SP+[144,192). -/
theorem reference_vector_stack_other (s : Arm64.State) (p : BitVec 64)
    (hp : 48≤(p-(s.sp+144#64)).toNat) :
    (referenceVectorStack s).read8 p=s.mem.read8 p := by
  change view (referenceVectorStack s) p=view s.mem p
  unfold referenceVectorStack
  rw [view_write128,view_write128,view_write128,NoCompiler.writeLE_other,NoCompiler.writeLE_other,
    NoCompiler.writeLE_other]
  · have E : p-(s.sp+160#64)=(p-(s.sp+144#64))-16#64 := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have H := (p-(s.sp+144#64)).isLt
    omega
  · have E : p-(s.sp+176#64)=(p-(s.sp+144#64))-32#64 := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have H := (p-(s.sp+144#64)).isLt
    omega
  · omega

theorem reference_vector_pair_stack_other (s : State) (p : BitVec 64)
    (hp : 48≤(p-(s.sp+144#64)).toNat) :
    (referenceVectorPairStack s).read8 p=s.mem.read8 p := by
  change view (referenceVectorPairStack s) p=view s.mem p
  unfold referenceVectorPairStack
  rw [view_write128,view_write128,NoCompiler.writeLE_other,NoCompiler.writeLE_other]
  · have E : p-(s.sp+160#64)=(p-(s.sp+144#64))-16#64 := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have H := (p-(s.sp+144#64)).isLt
    omega
  · have E : p-(s.sp+176#64)=(p-(s.sp+144#64))-32#64 := by bv_omega
    rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
    have H := (p-(s.sp+144#64)).isLt
    omega

private theorem stack_slots_separate (sp : BitVec 64) (a b : Nat)
    (ha : a=144 ∨ a=160 ∨ a=176) (hb : b=144 ∨ b=160 ∨ b=176) (hne : a≠b) :
    ∀ i<16, 16≤(sp+BitVec.ofNat 64 a+BitVec.ofNat 64 i-(sp+BitVec.ofNat 64 b)).toNat := by
  intro i hi
  have E : sp+BitVec.ofNat 64 a+BitVec.ofNat 64 i-(sp+BitVec.ofNat 64 b)=
      BitVec.ofNat 64 a+BitVec.ofNat 64 i-BitVec.ofNat 64 b := by bv_omega
  rw [E]
  have haBound : a+i<2^64 := by omega
  have hbBound : b<2^64 := by omega
  rw [← BitVec.ofNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt haBound,Nat.mod_eq_of_lt hbBound]
  omega

/-- All three broadcast stack slots read back exactly after the measured
stores; the proof includes mutual separation of the 16-byte slots. -/
theorem reference_vector_stack_values (s : Arm64.State) :
    (referenceVectorStack s).read128 (s.sp+144#64)=broadcast64 (s.readVReg64 25) ∧
    (referenceVectorStack s).read128 (s.sp+160#64)=broadcast64 (s.readVReg64 24) ∧
    (referenceVectorStack s).read128 (s.sp+176#64)=broadcast64 (s.readVReg64 20) := by
  unfold referenceVectorStack
  refine ⟨reference_write128_read _ _ _,?_,?_⟩
  · rw [reference_write128_read_other _ _ _ _ (stack_slots_separate s.sp 160 144 (by decide) (by decide) (by decide)),
      reference_write128_read_other _ _ _ _ (stack_slots_separate s.sp 160 176 (by decide) (by decide) (by decide)),
      reference_write128_read]
  · rw [reference_write128_read_other _ _ _ _ (stack_slots_separate s.sp 176 144 (by decide) (by decide) (by decide)),
      reference_write128_read]

private theorem reference_stack_read64_preserved (s : Arm64.State) (off : Nat)
    (h : off=64 ∨ off=96) :
    (referenceVectorStack s).read64 (s.sp+BitVec.ofNat 64 off)=
      s.mem.read64 (s.sp+BitVec.ofNat 64 off) := by
  have H (i : Nat) (hi : i<8) : (referenceVectorStack s).read8
      (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i)=s.mem.read8
        (s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
    apply reference_vector_stack_other
    have E : s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-(s.sp+144#64)=
        BitVec.ofNat 64 (off+i)-144#64 := by rw [BitVec.ofNat_add]; bv_omega
    rw [E,BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off+i<2^64 by omega)]
    omega
  unfold Memory.read64
  rw [H 0 (by decide),H 1 (by decide),H 2 (by decide),H 3 (by decide),H 4 (by decide),
    H 5 (by decide),H 6 (by decide),H 7 (by decide)]

theorem reference_vector_stack_count (s : Arm64.State) :
    (referenceVectorStack s).read64 (s.sp+96#64)=s.mem.read64 (s.sp+96#64) :=
  reference_stack_read64_preserved s 96 (by decide)

/-- Exact projection of the modeled entry state onto its loop registers
and live scalar constants. -/
theorem reference_vector_entry_frame (s : Arm64.State) :
    let t := referenceVectorEntryModel s
    t.regs.read 10=s.regs.read 9 ∧ t.regs.read 11=s.regs.read 27 ∧
    t.regs.read 12=s.mem.read64 (s.sp+96#64) ∧
    t.readVReg64 12=s.mem.read64 (s.sp+64#64) ∧
    t.readVReg128 29=broadcast64 (s.readVReg64 16) ∧
    t.readVReg128 30=broadcast64 (s.readVReg64 4) ∧
    t.readVReg128 31=broadcast64 (s.readVReg64 0) ∧
    t.mem=referenceVectorStack s ∧ t.sp=s.sp ∧ t.pc=s.pc+48#64 ∧ t.status=s.status ∧
    (∀ r : BitVec 5, r≠10 → r≠11 → r≠12 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r.toNat<9 ∨ (16≤r.toNat ∧ r.toNat≤25) →
      t.readVReg64 r=s.readVReg64 r) := by
  have X := reference_stack_read64_preserved s 64 (by decide)
  have C := reference_stack_read64_preserved s 96 (by decide)
  dsimp only
  unfold referenceVectorEntryModel
  simp (config := {decide := true}) only [State.writeVReg128,State.writeVReg64,State.readVReg64,
    State.readVReg128,State.advancePC,State.writeReg64,State.setMem,VRegFile.write,VRegFile.read,
    RegFile.write,RegFile.read,BitVec.add_assoc,ite_true,ite_false]
  simp (config := {decide := true}) only [BitVec.reduceAdd,BitVec.truncate_eq_setWidth]
  all_goals try simp only [X,C]
  all_goals try simp
  constructor
  · intro r h10 h11 h12
    rw [ite_eq_right h12,ite_eq_right h11,ite_eq_right h10]
  · intro r hr
    have h12 : r≠12#5 := by intro e; subst r; contradiction
    have h31 : r≠31#5 := by intro e; subst r; contradiction
    have h30 : r≠30#5 := by intro e; subst r; contradiction
    have h29 : r≠29#5 := by intro e; subst r; contradiction
    have h26 : r≠26#5 := by intro e; subst r; contradiction
    have h27 : r≠27#5 := by intro e; subst r; contradiction
    simp only [h12,h31,h30,h29,
      h26,h27,ite_false]

theorem reference_vector_entry_indices (s : Arm64.State) :
    (referenceVectorEntryModel s).readVReg128 12=(s.mem.read64 (s.sp+64#64)).zeroExtend 128 := by
  have X := reference_stack_read64_preserved s 64 (by decide)
  unfold referenceVectorEntryModel
  simp [State.writeVReg64,State.writeVReg128,State.readVReg128,State.advancePC,VRegFile.read,
    VRegFile.write,State.writeReg64,State.setMem,X]

/-- The initial stack and source/output geometry for the actual reference
vector entry. All memory facts refer to the state before the stack stores. -/
structure ReferenceVectorEntryMemory (s : Arm64.State) (src : Nat → Fin 65536) (g : Nat) : Prop where
  stackAligned : s.spAligned=true
  scratchWrite : ∀ off : Nat, off=144 ∨ off=160 ∨ off=176 → s.mem.canWrite (s.sp+BitVec.ofNat 64 off) 16=true
  scratchRead : ∀ off : Nat, off=144 ∨ off=160 ∨ off=176 → s.mem.canRead (s.sp+BitVec.ofNat 64 off) 16=true
  countRead : s.mem.canRead (s.sp+96#64) 8=true
  indexRead : s.mem.canRead (s.sp+64#64) 8=true
  count : s.mem.read64 (s.sp+96#64)=BitVec.ofNat 64 (2*g)
  indices : s.mem.read64 (s.sp+64#64)=0x0000000100000000
  source : ∀ j<g, ∀ i<2, lane32 ((s.mem.read64 (s.regs.read 9+BitVec.ofNat 64 (8*j))).zeroExtend 128) i=
    disparity32 (BitVec.ofNat 16 (src (2*j+i)).val)
  reads : ∀ j<g, s.mem.canRead (s.regs.read 9+BitVec.ofNat 64 (8*j)) 8=true
  writes : ∀ j<g, s.mem.canWrite (s.regs.read 27+BitVec.ofNat 64 (24*j)) 24=true
  sourceSeparate : ∀ j<g, ∀ k<g, ∀ i<8,
    24≤(s.regs.read 9+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i-
      (s.regs.read 27+BitVec.ofNat 64 (24*k))).toNat
  scratchSourceSeparate : ∀ j<g, ∀ i<8,
    48≤(s.regs.read 9+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i-(s.sp+144#64)).toNat
  stackSeparate : ∀ off : Nat, off=144 ∨ off=160 ∨ off=176 → ∀ k<g, ∀ i<16,
    24≤(s.sp+BitVec.ofNat 64 off+BitVec.ofNat 64 i-
      (s.regs.read 27+BitVec.ofNat 64 (24*k))).toNat

private theorem reference_stack_read64_other (s : Arm64.State) (p : BitVec 64)
    (sep : ∀ i<8, 48≤(p+BitVec.ofNat 64 i-(s.sp+144#64)).toNat) :
    (referenceVectorStack s).read64 p=s.mem.read64 p := by
  have H (i : Nat) (hi : i<8) : (referenceVectorStack s).read8 (p+BitVec.ofNat 64 i)=
      s.mem.read8 (p+BitVec.ofNat 64 i) := reference_vector_stack_other s _ (sep i hi)
  unfold Memory.read64
  rw [H 0 (by decide),H 1 (by decide),H 2 (by decide),H 3 (by decide),H 4 (by decide),
    H 5 (by decide),H 6 (by decide),H 7 (by decide)]

private theorem reference_low_lane (v : BitVec 128) : lane64 v 0=v.truncate 64 := by
  unfold lane64 getSimdLane
  bv_decide

/-- The measured vector setup establishes the complete initial vector suffix
invariant from the scalar Q constants and initial row memory. -/
theorem reference_vector_entry_suffix (s : Arm64.State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) (src : Nat → Fin 65536) (g : Nat)
    (pc : s.pc=0x15835c#64)
    (Q : ScalarTailConstants s width height y m)
    (M : ReferenceVectorEntryMemory s src g) :
    StandardVectorSuffix width height y m src 0 g (execWords standardVectorEntryWords s) := by
  have E := reference_vector_entry_effect s M.stackAligned (M.scratchWrite 160 (by decide))
    (M.scratchWrite 176 (by decide)) (M.scratchWrite 144 (by decide)) M.countRead M.indexRead
  rw [E]
  let t := referenceVectorEntryModel s
  have F := reference_vector_entry_frame s
  obtain ⟨r10,r11,r12,v12,v29,v30,v31,mem,sp,PC,status,regs,simd⟩ := F
  have S := reference_vector_stack_values s
  have mono := reference_vector_stack_mono s
  have lane (r : BitVec 5) : lane64 (t.readVReg128 r) 0=t.readVReg64 r := reference_low_lane _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [PC,pc]; decide
  · rw [r12,M.count]
  · intro i hi
    constructor
    · rw [v31,broadcast64_lane _ i hi]; exact Q.y
    · rw [lane,simd 1 (by decide)]; exact Q.q00
    · rw [lane,simd 2 (by decide)]; exact Q.q01
    · rw [lane,simd 3 (by decide)]; exact Q.q02
    · rw [v30,broadcast64_lane _ i hi]; exact Q.q03
    · rw [lane,simd 5 (by decide)]; exact Q.q10
    · rw [lane,simd 6 (by decide)]; exact Q.q11
    · rw [lane,simd 7 (by decide)]; exact Q.q12
    · rw [v29,broadcast64_lane _ i hi]; exact Q.q13
    · rw [lane,simd 17 (by decide)]; exact Q.q20
    · rw [lane,simd 18 (by decide)]; exact Q.q21
    · rw [lane,simd 19 (by decide)]; exact Q.q22
    · rw [mem,sp,S.2.2,broadcast64_lane _ i hi]; exact Q.q23
    · rw [lane,simd 21 (by decide)]; exact Q.q30
    · rw [lane,simd 22 (by decide)]; exact Q.q31
    · rw [lane,simd 23 (by decide)]; exact Q.q32
    · rw [mem,sp,S.2.1,broadcast64_lane _ i hi]; exact Q.q33
    · rw [mem,sp,S.1,broadcast64_lane _ i hi]; exact Q.minimum
    · rw [regs 16 (by decide) (by decide) (by decide)]; exact Q.epsilon
    · rw [regs 17 (by decide) (by decide) (by decide)]; exact Q.bigZ
  · intro i hi
    rw [reference_vector_entry_indices,M.indices]
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> decide
  · intro j hj i hi
    rw [r10,mem,reference_stack_read64_other s _ (M.scratchSourceSeparate j hj)]
    simpa only [Nat.zero_add] using M.source j hj i hi
  · intro j hj
    rw [r10,mem]
    exact reference_mem_read_mono mono _ _ (M.reads j hj)
  · intro j hj
    rw [r11,mem,reference_mem_write_mono mono]
    exact M.writes j hj
  · unfold State.spAligned; rw [sp]; exact M.stackAligned
  · intro off ho
    rw [sp,mem]
    exact reference_mem_read_mono mono _ _ (M.scratchRead off ho)
  · intro j hj k hk i hi
    rw [r10,r11]
    exact M.sourceSeparate j hj k hk i hi
  · intro off ho k hk i hi
    rw [sp,r11]
    exact M.stackSeparate off ho k hk i hi

/-- The setup also preserves the scalar-tail constants and all its converted
input bytes that are separated from the broadcast scratch region. -/
theorem reference_vector_entry_tail (s : Arm64.State) (width height : Fin 2593)
    (y : Fin 2592) (m : Fin 65536) (src : Nat → Fin 65536) (g n : Nat)
    (Q : ScalarTailConstants s width height y m)
    (M : ReferenceVectorEntryMemory s src g)
    (tail : ScalarTailMemory s src g n (s.regs.read 27))
    (sep : ∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
      BitVec.ofNat 64 i-(s.sp+144#64)).toNat) :
    let a := execWords standardVectorEntryWords s
    ScalarTailConstants a width height y m ∧ ScalarTailMemory a src g n (standardVectorBase a) := by
  have E := reference_vector_entry_effect s M.stackAligned (M.scratchWrite 160 (by decide))
    (M.scratchWrite 176 (by decide)) (M.scratchWrite 144 (by decide)) M.countRead M.indexRead
  dsimp only
  rw [E]
  have F := reference_vector_entry_frame s
  obtain ⟨r10,r11,r12,v12,v29,v30,v31,mem,sp,PC,status,regs,simd⟩ := F
  have base : standardVectorBase (referenceVectorEntryModel s)=s.regs.read 27 := r11
  have source : (referenceVectorEntryModel s).regs.read 9=s.regs.read 9 :=
    regs 9 (by decide) (by decide) (by decide)
  have mono := reference_vector_stack_mono s
  constructor
  · constructor
    · rw [simd 0 (by decide)]; exact Q.y
    · rw [simd 8 (by decide)]; exact Q.q0
    · rw [simd 1 (by decide)]; exact Q.q00
    · rw [simd 2 (by decide)]; exact Q.q01
    · rw [simd 3 (by decide)]; exact Q.q02
    · rw [simd 4 (by decide)]; exact Q.q03
    · rw [simd 5 (by decide)]; exact Q.q10
    · rw [simd 6 (by decide)]; exact Q.q11
    · rw [simd 7 (by decide)]; exact Q.q12
    · rw [simd 16 (by decide)]; exact Q.q13
    · rw [simd 17 (by decide)]; exact Q.q20
    · rw [simd 18 (by decide)]; exact Q.q21
    · rw [simd 19 (by decide)]; exact Q.q22
    · rw [simd 20 (by decide)]; exact Q.q23
    · rw [simd 21 (by decide)]; exact Q.q30
    · rw [simd 22 (by decide)]; exact Q.q31
    · rw [simd 23 (by decide)]; exact Q.q32
    · rw [simd 24 (by decide)]; exact Q.q33
    · rw [simd 25 (by decide)]; exact Q.minimum
    · rw [regs 16 (by decide) (by decide) (by decide)]; exact Q.epsilon
    · rw [regs 17 (by decide) (by decide) (by decide)]; exact Q.bigZ
  · constructor
    · intro j hj
      rw [source,mem]
      have H : (referenceVectorStack s).read32 (s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j)))=
        s.mem.read32 (s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))) := by
        apply read32_preserved
        intro i hi
        exact reference_vector_stack_other s _ (sep j hj i hi)
      rw [H]; exact tail.source j hj
    · intro j hj
      rw [source,mem]
      exact reference_mem_read_mono mono _ _ (tail.reads j hj)
    · intro j hj k hk
      rw [base,mem,reference_mem_write_mono mono]
      exact tail.writes j hj k hk
    · intro j hj i hi
      rw [source,base]
      exact tail.vectorSeparate j hj i hi
    · intro j hj k hk i hi
      rw [source,base]
      exact tail.scalarSeparate j hj k hk i hi

/-- Transport the initial row memory contract through memory-preserving
caller preparation with unchanged stack and row bases. -/
theorem reference_vector_entry_memory_frame (s t : Arm64.State) (src : Nat → Fin 65536) (g : Nat)
    (M : ReferenceVectorEntryMemory s src g)
    (mem : t.mem=s.mem) (sp : t.sp=s.sp)
    (source : t.regs.read 9=s.regs.read 9) (output : t.regs.read 27=s.regs.read 27) :
    ReferenceVectorEntryMemory t src g := by
  constructor
  · unfold State.spAligned; rw [sp]; exact M.stackAligned
  · rw [mem,sp]; exact M.scratchWrite
  · rw [mem,sp]; exact M.scratchRead
  · rw [mem,sp]; exact M.countRead
  · rw [mem,sp]; exact M.indexRead
  · rw [mem,sp]; exact M.count
  · rw [mem,sp]; exact M.indices
  · rw [mem,source]; exact M.source
  · rw [mem,source]; exact M.reads
  · rw [mem,output]; exact M.writes
  · rw [source,output]; exact M.sourceSeparate
  · rw [source,sp]; exact M.scratchSourceSeparate
  · rw [sp,output]; exact M.stackSeparate

theorem reference_scalar_tail_memory_frame (s t : Arm64.State) (src : Nat → Fin 65536)
    (g n : Nat) (outBase : BitVec 64) (M : ScalarTailMemory s src g n outBase)
    (mem : t.mem=s.mem) (source : t.regs.read 9=s.regs.read 9) :
    ScalarTailMemory t src g n outBase := by
  constructor
  · rw [mem,source]; exact M.source
  · rw [mem,source]; exact M.reads
  · rw [mem]; exact M.writes
  · rw [source]; exact M.vectorSeparate
  · rw [source]; exact M.scalarSeparate

end StereoApprox.Canonical
