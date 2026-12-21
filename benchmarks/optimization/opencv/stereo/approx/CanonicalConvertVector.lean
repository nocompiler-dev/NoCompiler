import CanonicalConvert
import CanonicalCallerWLanes

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.FP NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem convert_widen_low (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x0f10a485] s).readVReg128 5) i=(lane16 (s.readVReg128 4) i).signExtend 32 := by
  exact sshll16_lane ((default : Arm64.State).writeVReg128 2 (s.readVReg128 4)) i hi

private theorem high_half_lane (v : BitVec 128) (i : Nat) (hi : i<4) :
    lane16 ((v.extractLsb' 64 64).zeroExtend 128) i=lane16 v (i+4) := by
  have H : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;> unfold lane16 getSimdLane <;> bv_decide

theorem convert_widen_high (s : Arm64.State) (i : Nat) (hi : i<4) :
    lane32 ((execWords [0x4f10a484] s).readVReg128 4) i=(lane16 (s.readVReg128 4) (i+4)).signExtend 32 := by
  let a := (default : Arm64.State).writeVReg128 2 (((s.readVReg128 4).extractLsb' 64 64).zeroExtend 128)
  have H := sshll16_lane a i hi
  have E : lane32 ((execWords [0x4f10a484] s).readVReg128 4) i=lane32 ((execWords [0x0f10a444] a).readVReg128 4) i := by
    let v := s.readVReg128 4
    have J : v >>> 64 = (((v.extractLsb' 64 64).zeroExtend 128).truncate 64).zeroExtend 128 := by
      have K (x : BitVec 128) : x >>> 64 = (((x.extractLsb' 64 64).zeroExtend 128).truncate 64).zeroExtend 128 := by bv_decide
      exact K v
    change lane32 ((List.range 4).foldl (fun acc j => acc ||| (intToSimdLane 32
      (simdLaneSInt 16 (getSimdLane (v >>> 64) 16 j) * Int.ofNat (1 <<< 0)) <<< (j*32))) 0#128) i =
      lane32 ((List.range 4).foldl (fun acc j => acc ||| (intToSimdLane 32
      (simdLaneSInt 16 (getSimdLane (((v.extractLsb' 64 64).zeroExtend 128).truncate 64 |>.zeroExtend 128) 16 j) * Int.ofNat (1 <<< 0)) <<< (j*32))) 0#128) i
    rw [J]
  rw [E,H]
  change (lane16 (((s.readVReg128 4).extractLsb' 64 64).zeroExtend 128) i).signExtend 32=_
  rw [high_half_lane _ i hi]

theorem scvtf32_lane (v : BitVec 128) (i : Nat) (hi : i<4) :
    lane32 (simdIntToFp true false false v).1 i=evalIntToFp32_32 false (lane32 v i) := by
  change lane32 (genSimdLanes true 32 fun j => (evalIntToFp32_32 false (lane32 v j)).zeroExtend 128) i=_
  unfold lane32
  rw [getSimdLane_trunc32,laneN_gen (by decide),ite_eq_left (show i<(if true then 128 else 64)/32 from hi),ofNat_zext32]
  simp

theorem fmla32_elem_lane (a x coeff : BitVec 128) (i : Nat) (hi : i<4) :
    lane32 (simdFpElem true false 0#2 0#2 a x coeff).1 i=
      fpFma32 (lane32 a i) (lane32 x i) (lane32 coeff 0) := by
  change lane32 (genSimdLanes true 32 (fun j =>
    (fpFma32 (lane32 a j) (lane32 x j) (lane32 coeff 0)).zeroExtend 128)) i=_
  unfold lane32
  rw [getSimdLane_trunc32,laneN_gen (by decide),ite_eq_left (show i<(if true then 128 else 64)/32 from hi),ofNat_zext32]
  simp

#print axioms convert_widen_low
#print axioms convert_widen_high
#print axioms scvtf32_lane
#print axioms fmla32_elem_lane

private theorem convert_vector_cut (s a b c d e f g t : Arm64.State)
    (ha : a=execWords [0x0f10a485] s)
    (hb : b=execWords [0x4e21d8a5] a)
    (hc : c=execWords [0x4f10a484] b)
    (hd : d=execWords [0x4e21d884] c)
    (he : e=execWords [0x4ea21c46] d)
    (hf : f=execWords [0x4ea21c47] e)
    (hg : g=execWords [0x4f8010a6] f)
    (ht : t=execWords [0x4f801087] g)
    (src : Nat → Fin 65536)
    (input : ∀ i<8, lane16 (s.readVReg128 4) i=BitVec.ofNat 16 (src i).val)
    (scale : lane32 (s.readVReg128 0) 0=0x3d800000)
    (bias : ∀ i<4, lane32 (s.readVReg128 2) i=0)
    (i : Nat) (hi : i<4) :
    lane32 (t.readVReg128 6) i=disparity32 (BitVec.ofNat 16 (src i).val) ∧
    lane32 (t.readVReg128 7) i=disparity32 (BitVec.ofNat 16 (src (i+4)).val) := by
  have A : a.readVReg128 0=s.readVReg128 0 ∧ a.readVReg128 2=s.readVReg128 2 ∧
      a.readVReg128 4=s.readVReg128 4 ∧ lane32 (a.readVReg128 5) i=(lane16 (s.readVReg128 4) i).signExtend 32 := by
    rw [ha]; exact ⟨rfl,rfl,rfl,convert_widen_low s i hi⟩
  have B : b.readVReg128 0=a.readVReg128 0 ∧ b.readVReg128 2=a.readVReg128 2 ∧ b.readVReg128 4=a.readVReg128 4 ∧
      lane32 (b.readVReg128 5) i=evalIntToFp32_32 false (lane32 (a.readVReg128 5) i) := by
    rw [hb]; exact ⟨rfl,rfl,rfl,scvtf32_lane _ i hi⟩
  have C : c.readVReg128 0=b.readVReg128 0 ∧ c.readVReg128 2=b.readVReg128 2 ∧ c.readVReg128 5=b.readVReg128 5 ∧
      lane32 (c.readVReg128 4) i=(lane16 (b.readVReg128 4) (i+4)).signExtend 32 := by
    rw [hc]; exact ⟨rfl,rfl,rfl,convert_widen_high b i hi⟩
  have D : d.readVReg128 0=c.readVReg128 0 ∧ d.readVReg128 2=c.readVReg128 2 ∧ d.readVReg128 5=c.readVReg128 5 ∧
      lane32 (d.readVReg128 4) i=evalIntToFp32_32 false (lane32 (c.readVReg128 4) i) := by
    rw [hd]; exact ⟨rfl,rfl,rfl,scvtf32_lane _ i hi⟩
  have E : e.readVReg128 0=d.readVReg128 0 ∧ e.readVReg128 2=d.readVReg128 2 ∧ e.readVReg128 4=d.readVReg128 4 ∧
      e.readVReg128 5=d.readVReg128 5 ∧ e.readVReg128 6=d.readVReg128 2 := by
    rw [he]; refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change d.readVReg128 2 ||| d.readVReg128 2=_
    simp
  have F : f.readVReg128 0=e.readVReg128 0 ∧ f.readVReg128 4=e.readVReg128 4 ∧ f.readVReg128 5=e.readVReg128 5 ∧
      f.readVReg128 6=e.readVReg128 6 ∧ f.readVReg128 7=e.readVReg128 2 := by
    rw [hf]; refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change e.readVReg128 2 ||| e.readVReg128 2=_
    simp
  have G : g.readVReg128 0=f.readVReg128 0 ∧ g.readVReg128 4=f.readVReg128 4 ∧ g.readVReg128 7=f.readVReg128 7 ∧
      lane32 (g.readVReg128 6) i=fpFma32 (lane32 (f.readVReg128 6) i) (lane32 (f.readVReg128 5) i) (lane32 (f.readVReg128 0) 0) := by
    rw [hg]; exact ⟨rfl,rfl,rfl,fmla32_elem_lane _ _ _ i hi⟩
  have T : t.readVReg128 6=g.readVReg128 6 ∧
      lane32 (t.readVReg128 7) i=fpFma32 (lane32 (g.readVReg128 7) i) (lane32 (g.readVReg128 4) i) (lane32 (g.readVReg128 0) 0) := by
    rw [ht]; exact ⟨rfl,fmla32_elem_lane _ _ _ i hi⟩
  constructor
  · rw [T.1,G.2.2.2,F.2.2.2.1,E.2.2.2.2,D.2.1,C.2.1,B.2.1,A.2.1,bias i hi,
      F.2.2.1,E.2.2.2.1,D.2.2.1,C.2.2.1,B.2.2.2,A.2.2.2,input i (by omega),
      F.1,E.1,D.1,C.1,B.1,A.1,scale]
    exact convert_fma_exact (src i)
  · rw [T.2,G.2.2.1,F.2.2.2.2,E.2.1,D.2.1,C.2.1,B.2.1,A.2.1,bias i hi,
      G.2.1,F.2.1,E.2.2.1,D.2.2.2,C.2.2.2,B.2.2.1,A.2.2.1,input (i+4) (by omega),
      G.1,F.1,E.1,D.1,C.1,B.1,A.1,scale]
    exact convert_fma_exact (src (i+4))

theorem convert_vector_arithmetic (s : Arm64.State)
    (src : Nat → Fin 65536)
    (input : ∀ i<8, lane16 (s.readVReg128 4) i=BitVec.ofNat 16 (src i).val)
    (scale : lane32 (s.readVReg128 0) 0=0x3d800000)
    (bias : ∀ i<4, lane32 (s.readVReg128 2) i=0)
    (i : Nat) (hi : i<4) :
    let t := execWords convertVectorWords s
    lane32 (t.readVReg128 6) i=disparity32 (BitVec.ofNat 16 (src i).val) ∧
    lane32 (t.readVReg128 7) i=disparity32 (BitVec.ofNat 16 (src (i+4)).val) := by
  let a := execWords [0x0f10a485] s
  let b := execWords [0x4e21d8a5] a
  let c := execWords [0x4f10a484] b
  let d := execWords [0x4e21d884] c
  let e := execWords [0x4ea21c46] d
  let f := execWords [0x4ea21c47] e
  let g := execWords [0x4f8010a6] f
  let t := execWords [0x4f801087] g
  have R := convert_vector_cut s a b c d e f g t rfl rfl rfl rfl rfl rfl rfl rfl src input scale bias i hi
  dsimp only [convertVectorWords]
  simp only [exec_cons]
  exact R

#print axioms convert_vector_arithmetic

private def ConvertFrame (s t : Arm64.State) (n : Nat) : Prop :=
  t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧ t.sp=s.sp ∧
  t.pc=s.pc+BitVec.ofNat 64 (4*n) ∧
  (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 ∨ r=3 → t.readVReg128 r=s.readVReg128 r)

private theorem convert_single_frame (s : Arm64.State) (w : BitVec 32) (h : w ∈ convertVectorWords) :
    ConvertFrame s (execWords [w] s) 1 := by
  simp only [convertVectorWords,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h
  all_goals
    subst w
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl <;> rfl

private theorem convert_list_frame (s : Arm64.State) (ws : List (BitVec 32))
    (h : ∀ w ∈ ws, w ∈ convertVectorWords) : ConvertFrame s (execWords ws s) ws.length := by
  induction ws generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,fun _ _ => rfl⟩
  | cons w ws ih =>
    let a := execWords [w] s
    have A := convert_single_frame s w (h w (by simp))
    have B := ih a (fun v hv => h v (by simp [hv]))
    have E : execWords (w::ws) s=execWords ws a := rfl
    rw [E]
    refine ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans A.2.2.1,
      B.2.2.2.1.trans A.2.2.2.1,?_,fun r hr => (B.2.2.2.2.2 r hr).trans (A.2.2.2.2.2 r hr)⟩
    rw [B.2.2.2.2.1,A.2.2.2.2.1,List.length_cons,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega

theorem convert_vector_frame (s : Arm64.State) :
    let t := execWords convertVectorWords s
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.status=s.status ∧ t.sp=s.sp ∧
    t.pc=s.pc+32#64 ∧
    (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 ∨ r=3 → t.readVReg128 r=s.readVReg128 r) :=
  convert_list_frame s convertVectorWords (fun _ h => h)

#print axioms convert_vector_frame

end StereoApprox.Canonical
