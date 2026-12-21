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

structure ConvertVectorHead (width i : Nat) (src : Nat → Fin 65536) (s : Arm64.State) : Prop where
  pc : s.pc=0x1415d0
  index : s.regs.read 16=BitVec.ofNat 64 i
  widthReg : (s.regs.read 6).truncate 32=BitVec.ofNat 32 width
  limit : (s.regs.read 10).truncate 32=BitVec.ofNat 32 (width-8)
  bound : i+8≤width
  widthBound : width≤2592
  scale : lane32 (s.readVReg128 0) 0=0x3d800000
  bias : ∀ j<4, lane32 (s.readVReg128 2) j=0
  separateBase : s.regs.read 0≠s.regs.read 4
  reads : ∀ j, j+8≤width → s.mem.canRead (convertBlockIn s j) 16=true
  values : ∀ j<width, s.mem.read16 (convertBlockIn s j)=BitVec.ofNat 16 (src j).val
  writes0 : ∀ j, j+8≤width → s.mem.canWrite (convertBlockOut s j) 16=true
  writes1 : ∀ j, j+8≤width → s.mem.canWrite (convertBlockOut s j+16#64) 16=true
  separate : ∀ j<width, ∀ k<2,
    4*width≤(convertBlockIn s j+BitVec.ofNat 64 k-s.regs.read 4).toNat

def convertRowStep (width i : Nat) (s : Arm64.State) :=
  let a := execWords convertBlockWords s
  let b := execWords (convertVectorControlWords.take 3) a
  convertTailControl i width b

private theorem convert_row_block_mono (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    MemMono m (m.write128 a v) := by
  unfold Memory.write128
  exact MemMono.trans (memMono_writeSized m .X64 a (v.extractLsb' 0 64))
    (memMono_writeSized _ .X64 _ _)

private theorem convert_row_step_cut (s a b t : Arm64.State) (width i : Nat) (src : Nat → Fin 65536)
    (ha : a=execWords convertBlockWords s)
    (hb : b=execWords (convertVectorControlWords.take 3) a)
    (ht : t=convertTailControl i width b)
    (h : ConvertVectorHead width i src s) :
    (∀ j<8, t.mem.read32 (convertBlockOut s i+BitVec.ofNat 64 (4*j))=disparity32 (BitVec.ofNat 16 (src (i+j)).val)) ∧
    (∀ p, 32≤(p-convertBlockOut s i).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.status=s.status ∧ t.regs.read 4=s.regs.read 4 ∧
    (i+8=width → t.pc=0x14162c) ∧
    (i+8<width → ConvertVectorHead width (min (i+8) (width-8)) src t) := by
  have Bound := h.bound
  have Width := h.widthBound
  let k : Fin 2593 := ⟨i,by omega⟩
  have Vals : ∀ j<8, s.mem.read16 (convertBlockIn s i+BitVec.ofNat 64 (2*j))=BitVec.ofNat 16 (src (i+j)).val := by
    intro j hj
    have E : convertBlockIn s i+BitVec.ofNat 64 (2*j)=convertBlockIn s (i+j) := by
      unfold convertBlockIn; rw [add_offsets,show 2*i+2*j=2*(i+j) by omega]
    rw [E]; exact h.values _ (by omega)
  let c := execWords ((convertVectorEntryWords.drop 1)++convertVectorWords) s
  have A : (∀ j<8, a.mem.read32 (convertBlockOut s i+BitVec.ofNat 64 (4*j))=
      disparity32 (BitVec.ofNat 16 (src (i+j)).val)) ∧
      (∀ p, 32≤(p-convertBlockOut s i).toNat → a.mem.read8 p=s.mem.read8 p) ∧
      a.pc=0x141600 ∧ a.status=s.status ∧
      (∀ r : BitVec 5, r≠15 → a.regs.read r=s.regs.read r) ∧ a.sp=s.sp ∧
      (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 ∨ r=3 → a.readVReg128 r=s.readVReg128 r) ∧
      a.mem=(s.mem.write128 (convertBlockOut s i) (c.readVReg128 6)).write128
        (convertBlockOut s i+16#64) (c.readVReg128 7) := by
    rw [ha]
    exact convert_vector_block s k (fun j => src (i+j)) h.pc h.index (h.reads i Bound) Vals h.scale h.bias
      (h.writes0 i Bound) (h.writes1 i Bound)
  have B : b.regs.read 15=BitVec.ofNat 64 (i+8) ∧
      b.mem=a.mem ∧ b.status=a.status ∧ b.sp=a.sp ∧
      (∀ r : BitVec 5, r≠15 → b.regs.read r=a.regs.read r) ∧
      (∀ r : BitVec 5, b.readVReg128 r=a.readVReg128 r) ∧
      b.pc=(if i+8=width then 0x14162c else 0x14160c) := by
    rw [hb]
    exact convert_advance_bounded a i width A.2.2.1 Bound Width
      ((A.2.2.2.2.1 16 (by decide)).trans h.index)
      (by rw [A.2.2.2.2.1 6 (by decide)]; exact h.widthReg)
  have G (r : BitVec 5) (hr : r≠15) : b.regs.read r=s.regs.read r :=
    (B.2.2.2.2.1 r hr).trans (A.2.2.2.2.1 r hr)
  have Mono : MemMono s.mem a.mem := by rw [A.2.2.2.2.2.2.2]; exact MemMono.trans (convert_row_block_mono _ _ _) (convert_row_block_mono _ _ _)
  by_cases last : i+8=width
  · have E : t=b := by rw [ht]; unfold convertTailControl; rw [ite_eq_left last]
    rw [E]
    refine ⟨?_,?_,B.2.2.1.trans A.2.2.2.1,G 4 (by decide),?_,?_⟩
    · intro j hj; rw [B.2.1]; exact A.1 j hj
    · intro p hp; rw [B.2.1]; exact A.2.1 p hp
    · intro _; rw [B.2.2.2.2.2.2,ite_eq_left last]
    · intro H; omega
  · have N : i+8<width := by omega
    have T : t.regs.read 16=BitVec.ofNat 64 (min (i+8) (width-8)) ∧
        t.mem=b.mem ∧ t.status=b.status ∧ t.sp=b.sp ∧
        (∀ r : BitVec 5, r≠16 → t.regs.read r=b.regs.read r) ∧
        (∀ r : BitVec 5, t.readVReg128 r=b.readVReg128 r) ∧ t.pc=0x1415d0 := by
      rw [ht]
      exact convert_tail_control b i width N Width (B.2.2.2.2.2.2.trans (ite_eq_right last)) B.1
        (by rw [G 10 (by decide)]; exact h.limit)
        (by rw [G 0 (by decide),G 4 (by decide)]; exact h.separateBase)
    have M : t.mem=a.mem := T.2.1.trans B.2.1
    have R (r : BitVec 5) (h15 : r≠15) (h16 : r≠16) : t.regs.read r=s.regs.read r :=
      (T.2.2.2.2.1 r h16).trans (G r h15)
    have U (r : BitVec 5) (hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3) : t.readVReg128 r=s.readVReg128 r :=
      (T.2.2.2.2.2.1 r).trans ((B.2.2.2.2.2.1 r).trans (A.2.2.2.2.2.2.1 r hr))
    have In (j : Nat) : convertBlockIn t j=convertBlockIn s j := by unfold convertBlockIn; rw [R 0 (by decide) (by decide)]
    have Out (j : Nat) : convertBlockOut t j=convertBlockOut s j := by unfold convertBlockOut; rw [R 4 (by decide) (by decide)]
    have F : ∀ p, 4*width≤(p-s.regs.read 4).toNat → t.mem.read8 p=s.mem.read8 p := by
      intro p hp
      rw [M]
      apply A.2.1
      unfold convertBlockOut
      have E : p-(s.regs.read 4+BitVec.ofNat 64 (4*i))=(p-s.regs.read 4)-BitVec.ofNat 64 (4*i) := by bv_omega
      rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4*i<2^64 by omega)]
      have := (p-s.regs.read 4).isLt
      omega
    refine ⟨?_,?_,T.2.2.1.trans (B.2.2.1.trans A.2.2.2.1),R 4 (by decide) (by decide),fun e => absurd e last,?_⟩
    · intro j hj; rw [M]; exact A.1 j hj
    · intro p hp; rw [M]; exact A.2.1 p hp
    · intro _
      refine ⟨T.2.2.2.2.2.2,T.1,?_,?_,by omega,Width,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · rw [R 6 (by decide) (by decide)]; exact h.widthReg
      · rw [R 10 (by decide) (by decide)]; exact h.limit
      · rw [U 0 (by decide)]; exact h.scale
      · intro j hj; rw [U 2 (by decide)]; exact h.bias j hj
      · rw [R 0 (by decide) (by decide),R 4 (by decide) (by decide)]; exact h.separateBase
      · intro j hj; rw [M,In]; exact w_mono_read Mono _ _ (h.reads j hj)
      · intro j hj
        rw [In]
        have E : t.mem.read16 (convertBlockIn s j)=s.mem.read16 (convertBlockIn s j) := by
          unfold Memory.read16
          rw [F _ (by simpa using h.separate j hj 0 (by decide)),F _ (by simpa using h.separate j hj 1 (by decide))]
        rw [E,h.values j hj]
      · intro j hj; rw [M,Out,w_mono_write Mono]; exact h.writes0 j hj
      · intro j hj; rw [M,Out,w_mono_write Mono]; exact h.writes1 j hj
      · intro j hj k hk; rw [In,R 4 (by decide) (by decide)]; exact h.separate j hj k hk

#print axioms convert_row_step_cut

theorem convert_row_step (s : Arm64.State) (width i : Nat) (src : Nat → Fin 65536)
    (h : ConvertVectorHead width i src s) :
    let t := convertRowStep width i s
    (∀ j<8, t.mem.read32 (convertBlockOut s i+BitVec.ofNat 64 (4*j))=disparity32 (BitVec.ofNat 16 (src (i+j)).val)) ∧
    (∀ p, 32≤(p-convertBlockOut s i).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.status=s.status ∧ t.regs.read 4=s.regs.read 4 ∧
    (i+8=width → t.pc=0x14162c) ∧
    (i+8<width → ConvertVectorHead width (min (i+8) (width-8)) src t) :=
  convert_row_step_cut s _ _ (convertRowStep width i s) width i src rfl rfl rfl h

def convertRowRun (width i : Nat) (s : Arm64.State) : Arm64.State :=
  let t := convertRowStep width i s
  if i+8<width then convertRowRun width (min (i+8) (width-8)) t else t
termination_by width-i
decreasing_by omega

theorem convert_vector_row_exact (width i : Nat) (src : Nat → Fin 65536) (s : Arm64.State)
    (h : ConvertVectorHead width i src s)
    (prior : ∀ j<i, s.mem.read32 (s.regs.read 4+BitVec.ofNat 64 (4*j))=disparity32 (BitVec.ofNat 16 (src j).val)) :
    let t := convertRowRun width i s
    (∀ j<width, t.mem.read32 (s.regs.read 4+BitVec.ofNat 64 (4*j))=disparity32 (BitVec.ofNat 16 (src j).val)) ∧
    (∀ p, 4*width≤(p-s.regs.read 4).toNat → t.mem.read8 p=s.mem.read8 p) ∧
    t.pc=0x14162c ∧ t.status=s.status := by
  let t := convertRowStep width i s
  have S := convert_row_step s width i src h
  have E := convert_block_extend s t (s.regs.read 4) width i i
    (fun j => disparity32 (BitVec.ofNat 16 (src j).val)) (by omega) h.bound
    (by have := h.widthBound; omega) prior S.1 S.2.1
  rw [convertRowRun]
  by_cases last : i+8<width
  · rw [ite_eq_left last]
    have H := S.2.2.2.2.2 last
    have R := convert_vector_row_exact width (min (i+8) (width-8)) src t H
      (fun j hj => by rw [S.2.2.2.1]; exact E.1 j (by omega))
    refine ⟨?_,?_,R.2.2.1,R.2.2.2.trans S.2.2.1⟩
    · intro j hj
      rw [← S.2.2.2.1]
      exact R.1 j hj
    · intro p hp
      exact (R.2.1 p (by rw [S.2.2.2.1]; exact hp)).trans (E.2 p hp)
  · rw [ite_eq_right last]
    have eq : i+8=width := by have := h.bound; omega
    exact ⟨fun j hj => E.1 j (by omega),E.2,S.2.2.2.2.1 eq,S.2.2.1⟩
termination_by width-i
decreasing_by omega

#print axioms convert_vector_row_exact

end StereoApprox.Canonical
