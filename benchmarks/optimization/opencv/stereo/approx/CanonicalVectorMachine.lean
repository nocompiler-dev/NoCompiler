import CanonicalVectorPixel

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Caller invariant at the measured two-pixel reference loop head. The
indices are binary32 bit patterns, the input memory contains the converted
float disparity row, and the stack contains broadcast canonical Q values. -/
structure StandardVectorHead (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) : Prop where
  q : ∀ i < 2, VectorLaneQ s i width height y m
  indices : ∀ i < 2, lane32 (s.readVReg128 12) i = BitVec.ofNat 32 (x.val+i)
  inputs : ∀ i < 2, lane32 ((s.mem.read64 (s.regs.read 10)).zeroExtend 128) i =
    disparity32 (BitVec.ofNat 16 (src (x.val+i)).val)
  inputReadable : s.mem.canRead (s.regs.read 10) 8 = true
  outputWritable : s.mem.canWrite (s.regs.read 11) 24 = true
  spAligned : s.spAligned = true
  wReadable : s.mem.canRead (s.sp+160#64) 16 = true
  zReadable : s.mem.canRead (s.sp+176#64) 16 = true
  minimumReadable : s.mem.canRead (s.sp+144#64) 16 = true

/-- Actual input load and conversion establish the arithmetic cut for either
lane; the Q and minimum contract is preserved by the decoded prefix. -/
theorem vector_head_cut (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m)
    (i : Nat) (hi : i<2) (hx : x.val+i<2592) :
    VectorLaneCut (execWords vectorInputWords s) i width height ⟨x.val+i,hx⟩ y (src (x.val+i)) m := by
  let t := execWords vectorInputWords s
  have A := vector_input_effect s h.inputReadable
  have F := vector_input_frame s h.inputReadable
  have Q := h.q i hi
  have live (j : BitVec 5) (h13 : j ≠ 13) (h14 : j ≠ 14) : t.readVReg128 j = s.readVReg128 j := F.2.2 j h13 h14
  refine ⟨?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [live 31 (by decide) (by decide)]; exact Q.y
    · rw [live 1 (by decide) (by decide)]; exact Q.q00
    · rw [live 2 (by decide) (by decide)]; exact Q.q01
    · rw [live 3 (by decide) (by decide)]; exact Q.q02
    · rw [live 30 (by decide) (by decide)]; exact Q.q03
    · rw [live 5 (by decide) (by decide)]; exact Q.q10
    · rw [live 6 (by decide) (by decide)]; exact Q.q11
    · rw [live 7 (by decide) (by decide)]; exact Q.q12
    · rw [live 29 (by decide) (by decide)]; exact Q.q13
    · rw [live 17 (by decide) (by decide)]; exact Q.q20
    · rw [live 18 (by decide) (by decide)]; exact Q.q21
    · rw [live 19 (by decide) (by decide)]; exact Q.q22
    · rw [A.2.2.2.1,F.1]; exact Q.q23
    · rw [live 21 (by decide) (by decide)]; exact Q.q30
    · rw [live 22 (by decide) (by decide)]; exact Q.q31
    · rw [live 23 (by decide) (by decide)]; exact Q.q32
    · rw [A.2.2.2.1,F.1]; exact Q.q33
    · rw [A.2.2.2.1,F.1]; exact Q.min
    · rw [A.2.2.1]; exact Q.epsilon
    · rw [A.2.2.1]; exact Q.bigZ
  · rw [A.1,vector_index_lane _ i hi,h.indices i hi]; rfl
  · rw [A.2.1]; exact h.inputs i hi

def standardVectorBlock := standardVectorWords.take 50

/-- Complete actual vector block: input conversion, four dot products,
minimum comparison, floating-point arithmetic and the six interleaved
output words. Includes the exact memory frame, pointer progression and PC. -/
theorem standard_vector_block_pixel (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m)
    (hx : x.val+1 < width.val) :
    let t := execWords standardVectorBlock s
    (∀ i < 2, ∀ c < 3,
      let p := standardPixel width.val height.val (x.val+i) y.val (BitVec.ofNat 16 (src (x.val+i)).val) (BitVec.ofNat 16 m.val)
      t.mem.read32 (s.regs.read 11+BitVec.ofNat 64 (12*i+4*c)) = if c=0 then p.1 else if c=1 then p.2.1 else p.2.2) ∧
    t.regs = (s.regs.write 10 (s.regs.read 10+8#64)).write 11 (s.regs.read 11+24#64) ∧
    t.status = s.status ∧ t.pc = s.pc+200#64 ∧
    t.readVReg128 10 = 0x0000000200000002 ∧ t.readVReg128 12 = s.readVReg128 12 ∧
    (∀ p, 24 ≤ (p-s.regs.read 11).toNat → t.mem.read8 p = s.mem.read8 p) := by
  let a := execWords vectorInputWords s
  let b := execWords vectorDotsWords a
  let t := execWords vectorFinalWords b
  have A := vector_input_effect s h.inputReadable
  have AF := vector_input_frame s h.inputReadable
  have ha : a.spAligned = true := by unfold State.spAligned at *; rw [AF.1]; exact h.spAligned
  have h0 : a.mem.canRead (a.sp+160#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.wReadable
  have h1 : a.mem.canRead (a.sp+176#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.zReadable
  have hm : a.mem.canRead (a.sp+144#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.minimumReadable
  have B := vector_dots a ha h0 h1
  have hb : b.spAligned = true := by unfold State.spAligned at *; rw [B.2.2.2.2.2.2.2.1]; exact ha
  have hm' : b.mem.canRead (b.sp+144#64) 16 = true := by rw [B.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.1]; exact hm
  have T := vector_final b hb hm'
  have tr : t.regs = s.regs.write 10 (s.regs.read 10+8#64) := T.2.2.2.1.trans (B.2.2.2.2.2.1.trans A.2.2.1)
  have tb : t.regs.read 11 = s.regs.read 11 := by rw [tr]; rfl
  have tm : t.mem = s.mem := T.2.2.2.2.1.trans (B.2.2.2.2.2.2.1.trans A.2.2.2.1)
  have ts : t.status = s.status := T.2.2.2.2.2.2.1.trans (B.2.2.2.2.2.2.2.2.1.trans A.2.2.2.2)
  have tw : t.mem.canWrite (t.regs.read 11) 24 = true := by rw [tm,tb]; exact h.outputWritable
  have E := standard_vector_store_frame t tw
  have eq : execWords standardVectorBlock s = execWords [0x0c9f497a] t := by
    rw [show standardVectorBlock = vectorInputWords ++ vectorDotsWords ++ vectorFinalWords ++ [0x0c9f497a] by decide,
      exec_append,exec_append,exec_append]
  dsimp only
  rw [eq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi c hc
    have ix : x.val+i<2592 := by have H := width.isLt; omega
    have L := vector_cut_pixel a i hi width height ⟨x.val+i,ix⟩ y (src (x.val+i)) m
      (vector_head_cut s width height x y src m h i hi ix) ha h0 h1 hm
    dsimp only at L
    rw [exec_append] at L
    rw [E.1,← tb,standard_vector_readback t i c hi hc]
    have H : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases H with rfl|rfl|rfl
    · exact L.1
    · exact L.2.1
    · exact L.2.2
  · rw [E.2.1,tb,tr]
  · exact E.2.2.1.trans ts
  · rw [E.2.2.2.1,T.2.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.2.2.1,AF.2.1]; bv_omega
  · exact (congrArg (fun f : VRegFile => f.read 10) E.2.2.2.2).trans T.2.2.2.2.2.2.2.2.1
  · exact (congrArg (fun f : VRegFile => f.read 12) E.2.2.2.2).trans (T.2.2.2.2.2.2.2.2.2.trans (B.2.2.2.2.2.2.2.2.2.2.trans (AF.2.2 12 (by decide) (by decide))))
  · intro p hp
    rw [E.1]
    exact (standard_vector_other t p (by rw [tb]; exact hp)).trans (congrArg (fun mem : Arm64.Memory => mem.read8 p) tm)

/-- The reference vector arithmetic reads the prepared stack and input row;
only the actual ST3 changes memory, preserving permissions. -/
theorem standard_vector_block_mono (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m) :
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords standardVectorBlock s).mem := by
  let a := execWords vectorInputWords s
  let b := execWords vectorDotsWords a
  let t := execWords vectorFinalWords b
  have A := vector_input_effect s h.inputReadable
  have AF := vector_input_frame s h.inputReadable
  have ha : a.spAligned = true := by unfold State.spAligned at *; rw [AF.1]; exact h.spAligned
  have h0 : a.mem.canRead (a.sp+160#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.wReadable
  have h1 : a.mem.canRead (a.sp+176#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.zReadable
  have hm : a.mem.canRead (a.sp+144#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.minimumReadable
  have B := vector_dots a ha h0 h1
  have hb : b.spAligned = true := by unfold State.spAligned at *; rw [B.2.2.2.2.2.2.2.1]; exact ha
  have hm' : b.mem.canRead (b.sp+144#64) 16 = true := by rw [B.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.1]; exact hm
  have T := vector_final b hb hm'
  have tr : t.regs = s.regs.write 10 (s.regs.read 10+8#64) := T.2.2.2.1.trans (B.2.2.2.2.2.1.trans A.2.2.1)
  have tb : t.regs.read 11 = s.regs.read 11 := by rw [tr]; rfl
  have tm : t.mem = s.mem := T.2.2.2.2.1.trans (B.2.2.2.2.2.2.1.trans A.2.2.2.1)
  have tw : t.mem.canWrite (t.regs.read 11) 24 = true := by rw [tm,tb]; exact h.outputWritable
  have E := standard_vector_store_frame t tw
  rw [show standardVectorBlock = vectorInputWords ++ vectorDotsWords ++ vectorFinalWords ++ [0x0c9f497a] by decide,
      exec_append,exec_append,exec_append]
  change NoCompiler.ISA.AArch64.Typed.MemMono s.mem (execWords [0x0c9f497a] t).mem
  rw [E.1,← tm]
  exact standard_vector_store_mono t

theorem standard_vector_block_sp (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m) :
    (execWords standardVectorBlock s).sp=s.sp := by
  let a := execWords vectorInputWords s
  let b := execWords vectorDotsWords a
  let t := execWords vectorFinalWords b
  have A := vector_input_effect s h.inputReadable
  have AF := vector_input_frame s h.inputReadable
  have ha : a.spAligned = true := by unfold State.spAligned at *; rw [AF.1]; exact h.spAligned
  have h0 : a.mem.canRead (a.sp+160#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.wReadable
  have h1 : a.mem.canRead (a.sp+176#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.zReadable
  have hm : a.mem.canRead (a.sp+144#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.minimumReadable
  have B := vector_dots a ha h0 h1
  have hb : b.spAligned = true := by unfold State.spAligned at *; rw [B.2.2.2.2.2.2.2.1]; exact ha
  have hm' : b.mem.canRead (b.sp+144#64) 16 = true := by rw [B.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.1]; exact hm
  have T := vector_final b hb hm'
  have tr : t.regs = s.regs.write 10 (s.regs.read 10+8#64) := T.2.2.2.1.trans (B.2.2.2.2.2.1.trans A.2.2.1)
  have tb : t.regs.read 11 = s.regs.read 11 := by rw [tr]; rfl
  have tm : t.mem = s.mem := T.2.2.2.2.1.trans (B.2.2.2.2.2.2.1.trans A.2.2.2.1)
  have tw : t.mem.canWrite (t.regs.read 11) 24 = true := by rw [tm,tb]; exact h.outputWritable
  have E := standard_vector_store_frame t tw
  rw [show standardVectorBlock = vectorInputWords ++ vectorDotsWords ++ vectorFinalWords ++ [0x0c9f497a] by decide,
      exec_append,exec_append,exec_append]
  change (execWords [0x0c9f497a] t).sp=s.sp
  exact (standard_vector_store_sp t tw).trans (T.2.2.2.2.2.1.trans (B.2.2.2.2.2.2.2.1.trans AF.1))

theorem standard_vector_block_live (s : Arm64.State) (width height : Fin 2593) (x y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (h : StandardVectorHead s width height x y src m) :
    ∀ r : BitVec 5, r.toNat<9 ∨ (16≤r.toNat ∧ r.toNat≤25) ∨ 29≤r.toNat →
      (execWords standardVectorBlock s).readVReg128 r=s.readVReg128 r := by
  let a := execWords vectorInputWords s
  let b := execWords vectorDotsWords a
  let t := execWords vectorFinalWords b
  have A := vector_input_effect s h.inputReadable
  have AF := vector_input_frame s h.inputReadable
  have ha : a.spAligned = true := by unfold State.spAligned at *; rw [AF.1]; exact h.spAligned
  have h0 : a.mem.canRead (a.sp+160#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.wReadable
  have h1 : a.mem.canRead (a.sp+176#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.zReadable
  have hm : a.mem.canRead (a.sp+144#64) 16 = true := by rw [A.2.2.2.1,AF.1]; exact h.minimumReadable
  have B := vector_dots a ha h0 h1
  have hb : b.spAligned = true := by unfold State.spAligned at *; rw [B.2.2.2.2.2.2.2.1]; exact ha
  have hm' : b.mem.canRead (b.sp+144#64) 16 = true := by rw [B.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2.1]; exact hm
  have T := vector_final b hb hm'
  have tr : t.regs = s.regs.write 10 (s.regs.read 10+8#64) := T.2.2.2.1.trans (B.2.2.2.2.2.1.trans A.2.2.1)
  have tb : t.regs.read 11 = s.regs.read 11 := by rw [tr]; rfl
  have tm : t.mem = s.mem := T.2.2.2.2.1.trans (B.2.2.2.2.2.2.1.trans A.2.2.2.1)
  have tw : t.mem.canWrite (t.regs.read 11) 24 = true := by rw [tm,tb]; exact h.outputWritable
  have E := standard_vector_store_frame t tw
  rw [show standardVectorBlock = vectorInputWords ++ vectorDotsWords ++ vectorFinalWords ++ [0x0c9f497a] by decide,
      exec_append,exec_append,exec_append]
  intro r hr
  have h13 : r≠13 := by intro e; subst r; contradiction
  have h14 : r≠14 := by intro e; subst r; contradiction
  have h15 : r≠15 := by intro e; subst r; contradiction
  have h26 : r≠26 := by intro e; subst r; contradiction
  have h27 : r≠27 := by intro e; subst r; contradiction
  have hprefix : r ∉ dotPrefixPairs.map Prod.snd := by
    exact (show ∀ q : BitVec 5, q.toNat<9 ∨ (16≤q.toNat ∧ q.toNat≤25) ∨ 29≤q.toNat → q ∉ dotPrefixPairs.map Prod.snd from by decide +kernel) r hr
  have hsuffix : r ∉ dotSuffixPairs.map Prod.snd := by
    exact (show ∀ q : BitVec 5, q.toNat<9 ∨ (16≤q.toNat ∧ q.toNat≤25) ∨ 29≤q.toNat → q ∉ dotSuffixPairs.map Prod.snd from by decide +kernel) r hr
  have hfirst : r ∉ postFirstPairs.map Prod.snd := by
    exact (show ∀ q : BitVec 5, q.toNat<9 ∨ (16≤q.toNat ∧ q.toNat≤25) ∨ 29≤q.toNat → q ∉ postFirstPairs.map Prod.snd from by decide +kernel) r hr
  have hlast : r ∉ postLastPairs.map Prod.snd := by
    exact (show ∀ q : BitVec 5, q.toNat<9 ∨ (16≤q.toNat ∧ q.toNat≤25) ∨ 29≤q.toNat → q ∉ postLastPairs.map Prod.snd from by decide +kernel) r hr
  exact (congrArg (fun f : VRegFile => f.read r) E.2.2.2.2).trans
    ((vector_final_live b hb hm' r h15 h26 hfirst hlast).trans
      ((vector_dots_live a ha h0 h1 r hprefix hsuffix h26 h27).trans (AF.2.2 r h13 h14)))

end StereoApprox.Canonical
