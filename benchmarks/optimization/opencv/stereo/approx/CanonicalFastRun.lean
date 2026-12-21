import CanonicalFast
import CanonicalCompose

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

abbrev admittedDisparity (d m : BitVec 16) : Prop := 16 ≤ d.toInt ∧ d.toInt ≤ 4096 ∧ d ≠ m

def fastPreW (d m : BitVec 16) : BitVec 32 :=
  if admittedDisparity d m then specializedDenominator32 d else 0x41200000

def fastPrePixel (width height x y : Nat) (d m : BitVec 16) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let W := fastPreW d m
  (specializedCoordinate (axis32 width x) W, specializedCoordinate (axis32 height y) W, specializedCoordinate 0x447a0000 W)

def fastPreWord (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start j : Nat) : BitVec 32 :=
  let x := start+j/3
  let p := fastPrePixel width.val height.val x y.val (BitVec.ofNat 16 (src x).val) (BitVec.ofNat 16 m.val)
  if j%3=0 then p.1 else if j%3=1 then p.2.1 else p.2.2

/-- The actual scalar-tail multiplication order agrees with the vector
order for the real denominator or the caller's positive placeholder. -/
theorem pre_order_exact (n : BitVec 32) (d m : Fin 65536)
    (hn : Finite64 (evalFpCvt32To64 n)) :
    StereoApprox.project64to32Ordered false n (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) =
      specializedCoordinate n (fastPreW (BitVec.ofNat 16 d.val) (BitVec.ofNat 16 m.val)) := by
  unfold StereoApprox.project64to32Ordered specializedCoordinate StereoApprox.reciprocalProductOrdered
  change evalFpCvt64To32 (fpMul64 (evalFpCvt32To64 n) (evalFp2Op64 1 0x3ff0000000000000 (evalFpCvt32To64 (fastPreW _ _)))) = _
  change _ = evalFpCvt64To32 (fpMul64 (evalFp2Op64 1 0x3ff0000000000000 (evalFpCvt32To64 (fastPreW _ _))) (evalFpCvt32To64 n))
  unfold fastPreW
  split
  · rw [← (denominator_exact d).1,(denominator_exact d).2]
    have H := ordered_inputs _ hn d
    exact congrArg evalFpCvt64To32 (mul_comm_order _ _ H.1 H.2)
  · have he : evalFpCvt32To64 0x41200000 = fallbackDenominator64 16 := by decide +kernel
    rw [he]
    have H := ordered_inputs _ hn ⟨16,by decide⟩
    exact congrArg evalFpCvt64To32 (mul_comm_order _ _ H.1 H.2)

/-- Fast vector head: exact precomputed float arrays and widened broadcast
Y/Z, with the actual measured row kernel registers and permissions. -/
structure FastVectorHead (s : Arm64.State) (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start : Nat) : Prop where
  hw : s.mem.canRead (s.regs.read 10) 16 = true
  hx : s.mem.canRead (s.regs.read 11) 16 = true
  ho : s.mem.canWrite (s.regs.read 12) 48 = true
  one : s.readVReg128 2 = 0x3ff00000000000003ff0000000000000
  y : lane64 (s.readVReg128 0) 0 = evalFpCvt32To64 (axis32 height.val y.val)
  z : lane64 (s.readVReg128 1) 0 = evalFpCvt32To64 0x447a0000
  x : ∀ i<4, lane32 (s.mem.read128 (s.regs.read 11)) i = axis32 width.val (start+i)
  w : ∀ i<4, lane32 (s.mem.read128 (s.regs.read 10)) i = fastPreW (BitVec.ofNat 16 (src (start+i)).val) (BitVec.ofNat 16 m.val)

/-- The actual FP64 vector iteration writes the source caller's pre-fallback
array bits and advances its output base by 48 bytes. -/
theorem fast_vector_exact_step (s : Arm64.State) (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start : Nat)
    (h : FastVectorHead s width height y src m start) (hp : s.pc=0x105cc#64) :
    ExactStep vBase 12 (fastPreWord width height y m src start) s (vectorLeft s) := by
  have F := vector64_iteration_frame s hp (vector64_block_frame s h.hw h.hx h.ho)
  have P := fast_vector_store s (axis32 height.val y.val) 0x447a0000 h.hw h.hx h.ho h.one h.y h.z
  have Q := vector64_phase_frame s hp (vector64_block_frame s h.hw h.hx h.ho)
  refine ⟨Q.base_next,Q.other,?_⟩
  intro j hj
  have hi : j/3<4 := by omega
  have hc : j%3<3 := by omega
  have he : 12*(j/3)+4*(j%3)=4*j := by omega
  have R := P (j/3) hi (j%3) hc
  rw [he,h.x (j/3) hi,h.w (j/3) hi] at R
  unfold vectorLeft vector64Iteration
  rw [exec_append,vector64_control_effect]
  change (execWords vector64Block s).mem.read32 _ = _
  unfold vBase
  rw [R]
  unfold fastPreWord fastPrePixel
  dsimp only
  by_cases h0 : j%3=0 <;> by_cases h1 : j%3=1 <;> simp [h0,h1]

/-- Fast scalar head, with the differing input register assignment of the
measured scalar tail. -/
structure FastScalarHead (s : Arm64.State) (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start : Nat) : Prop where
  hw : s.mem.canRead (s.regs.read 12) 4 = true
  hx : s.mem.canRead (s.regs.read 10) 4 = true
  ho0 : s.mem.canWrite (s.regs.read 11+(-8#64)) 8 = true
  ho1 : s.mem.canWrite (s.regs.read 11) 4 = true
  one : s.readVReg64 2 = 0x3ff0000000000000
  y : s.readVReg64 0 = evalFpCvt32To64 (axis32 height.val y.val)
  z : s.readVReg64 1 = evalFpCvt32To64 0x447a0000
  x : s.mem.read32 (s.regs.read 10) = axis32 width.val start
  w : s.mem.read32 (s.regs.read 12) = fastPreW (BitVec.ofNat 16 (src start).val) (BitVec.ofNat 16 m.val)

theorem fast_scalar_exact_step (s : Arm64.State) (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start : Nat)
    (h : FastScalarHead s width height y src m start) (hp : s.pc=0x1064c#64) (hs : start<2592) :
    ExactStep sBase 3 (fastPreWord width height y m src start) s (scalarLeft s) := by
  have Q := scalar64_phase_frame s hp (scalar64_block_frame s h.hw h.hx h.ho0 h.ho1)
  have P := fast_scalar_store s (axis32 height.val y.val) 0x447a0000 h.hw h.hx h.ho0 h.ho1 h.one h.y h.z
  refine ⟨Q.base_next,Q.other,?_⟩
  intro j hj
  have R := P j hj
  rw [h.x,h.w] at R
  unfold scalarLeft scalar64Iteration
  rw [exec_append,scalar64_control_effect]
  change (execWords scalar64Block s).mem.read32 _ = _
  unfold sBase
  rw [R]
  have hd : j/3=0 := by omega
  have hm : j%3=j := Nat.mod_eq_of_lt hj
  unfold fastPreWord fastPrePixel
  rw [hd,hm,Nat.add_zero]
  have hc : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hc with rfl|rfl|rfl
  · exact pre_order_exact _ _ _ (axis_finite width ⟨start,hs⟩)
  · exact pre_order_exact _ _ _ (axis_finite height y)
  · rfl

def FastVectorAdmitted (width height : Fin 2593) (y : Fin 2592) (src : Nat → Fin 65536) (m : Fin 65536) :
    Nat → Nat → Arm64.State → Prop
  | _,0,_ => True
  | start,n+1,s => FastVectorHead s width height y src m start ∧ s.pc=0x105cc#64 ∧
      FastVectorAdmitted width height y src m (start+4) n (vectorLeft s)

def FastScalarAdmitted (width height : Fin 2593) (y : Fin 2592) (src : Nat → Fin 65536) (m : Fin 65536) :
    Nat → Nat → Arm64.State → Prop
  | _,0,_ => True
  | start,n+1,s => FastScalarHead s width height y src m start ∧ s.pc=0x1064c#64 ∧ start<2592 ∧
      FastScalarAdmitted width height y src m (start+1) n (scalarLeft s)

theorem mono_read {a b : Memory}
    (h : NoCompiler.ISA.AArch64.Typed.MemMono a b) (p : BitVec 64) (n : Nat)
    (hr : a.canRead p n = true) : b.canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_eq_true] at hr ⊢
    have tail := ih (p+1#64) (by simp only [Memory.canRead, Bool.and_eq_true]; exact ⟨hr.1.2,hr.2.2⟩)
    simp only [Memory.canRead, Bool.and_eq_true] at tail
    refine ⟨⟨?_,tail.1⟩,?_,tail.2⟩
    · rw [h.1 p]; exact hr.1.1
    · cases e : b.isLazyFree p
      · rfl
      · have H := h.2 p e
        rw [H] at hr
        simp at hr

theorem mono_write {a b : Memory}
    (h : NoCompiler.ISA.AArch64.Typed.MemMono a b) (p : BitVec 64) (n : Nat) :
    b.canWrite p n=a.canWrite p n := by
  unfold Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm,h.1,ih]

/-- A scalar suffix has the complete prepared X/W inputs and disjoint output. -/
structure FastScalarSuffix (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x1064c
  count : s.regs.read 8=BitVec.ofNat 64 n
  one : s.readVReg64 2=0x3ff0000000000000
  y : s.readVReg64 0=evalFpCvt32To64 (axis32 height.val y.val)
  z : s.readVReg64 1=evalFpCvt32To64 0x447a0000
  x : ∀ j<n, s.mem.read32 (s.regs.read 10+BitVec.ofNat 64 (4*j))=axis32 width.val (start+j)
  w : ∀ j<n, s.mem.read32 (s.regs.read 12+BitVec.ofNat 64 (4*j))=
    fastPreW (BitVec.ofNat 16 (src (start+j)).val) (BitVec.ofNat 16 m.val)
  rx : ∀ j<n, s.mem.canRead (s.regs.read 10+BitVec.ofNat 64 (4*j)) 4=true
  rw : ∀ j<n, s.mem.canRead (s.regs.read 12+BitVec.ofNat 64 (4*j)) 4=true
  outPair : ∀ j<n, s.mem.canWrite (sBase s+BitVec.ofNat 64 (12*j)) 8=true
  outZ : ∀ j<n, s.mem.canWrite (s.regs.read 11+BitVec.ofNat 64 (12*j)) 4=true
  separate : ∀ r : BitVec 5, r=10 ∨ r=12 → ∀ j<n, ∀ k<n, ∀ i<4,
    12 ≤ (s.regs.read r+BitVec.ofNat 64 (4*j)+BitVec.ofNat 64 i-(sBase s+BitVec.ofNat 64 (12*k))).toNat

theorem fast_scalar_suffix_head (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : FastScalarSuffix width height y src m start (n+1) s) :
    FastScalarHead s width height y src m start := by
  exact ⟨by simpa using h.rw 0 (by omega),
    by simpa using h.rx 0 (by omega),
    by simpa [sBase] using h.outPair 0 (by omega),
    by simpa using h.outZ 0 (by omega),
    h.one,h.y,h.z,by simpa using h.x 0 (by omega),by simpa using h.w 0 (by omega)⟩

theorem fast_scalar_suffix_next (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n+1 ≤ width.val) (hn : 0<n)
    (h : FastScalarSuffix width height y src m start (n+1) s) :
    FastScalarSuffix width height y src m (start+1) n (scalarLeft s) := by
  have H := fast_scalar_suffix_head width height y src m start n s h
  have F := scalar64_iteration_frame s h.pc (scalar64_block_frame s H.hw H.hx H.ho0 H.ho1)
  have M := scalar64_iteration_mono s H.hw H.hx H.ho0 H.ho1
  let t := scalarLeft s
  have R (r : BitVec 5) (hr : r=10 ∨ r=12) : t.regs.read r=s.regs.read r+4#64 := by
    rcases hr with e|e <;> subst r
    all_goals change (execWords scalar64Iteration s).regs.read _ = _
    all_goals rw [F.regs]; rfl
  have O : t.regs.read 11=s.regs.read 11+12#64 := by
    change (execWords scalar64Iteration s).regs.read 11=_
    rw [F.regs]; rfl
  have base : sBase t=sBase s+12#64 := by unfold sBase; rw [O]; bv_omega
  have addr (r : BitVec 5) (hr : r=10 ∨ r=12) (j : Nat) :
      t.regs.read r+BitVec.ofNat 64 (4*j)=s.regs.read r+BitVec.ofNat 64 (4*(j+1)) := by
    rw [R r hr,show 4#64=BitVec.ofNat 64 4 by rfl,add_offsets,show 4+4*j=4*(j+1) by omega]
  have outAddr (j : Nat) : sBase t+BitVec.ofNat 64 (12*j)=sBase s+BitVec.ofNat 64 (12*(j+1)) := by
    rw [base,show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets,show 12+12*j=12*(j+1) by omega]
  have zAddr (j : Nat) : t.regs.read 11+BitVec.ofNat 64 (12*j)=s.regs.read 11+BitVec.ofNat 64 (12*(j+1)) := by
    rw [O,show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets,show 12+12*j=12*(j+1) by omega]
  have live (r : BitVec 5) (hr : r=0 ∨ r=1 ∨ r=2) : t.readVReg64 r=s.readVReg64 r :=
    congrArg (fun v : BitVec 128 => v.truncate 64) (F.live r hr)
  have preserved (r : BitVec 5) (hr : r=10 ∨ r=12) (j : Nat) (hj : j<n) :
      t.mem.read32 (s.regs.read r+BitVec.ofNat 64 (4*(j+1)))=
      s.mem.read32 (s.regs.read r+BitVec.ofNat 64 (4*(j+1))) := by
    apply read32_preserved
    intro i hi
    apply F.other
    simpa only [sBase,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero,show (12#64).toNat=12 by decide] using
      h.separate r hr (j+1) (by omega) 0 (by omega) i hi
  have pc : t.pc=0x1064c := by
    change (execWords scalar64Iteration s).pc=_
    rw [F.pc,h.count,ite_eq_right]
    intro e
    have E := congrArg BitVec.toNat e
    have hw := width.isLt
    simp [Nat.mod_eq_of_lt (show n+1<2^64 by omega)] at E
    omega
  have count : t.regs.read 8=BitVec.ofNat 64 n := by
    change (execWords scalar64Iteration s).regs.read 8=_
    rw [F.regs]
    change s.regs.read 8-1#64=_
    rw [h.count,BitVec.ofNat_add]; bv_omega
  refine ⟨pc,count,(live 2 (by decide)).trans h.one,(live 0 (by decide)).trans h.y,
    (live 1 (by decide)).trans h.z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [addr 10 (by decide),preserved 10 (by decide) j hj,show start+1+j=start+(j+1) by omega]
    exact h.x (j+1) (by omega)
  · intro j hj
    rw [addr 12 (by decide),preserved 12 (by decide) j hj,show start+1+j=start+(j+1) by omega]
    exact h.w (j+1) (by omega)
  · intro j hj
    rw [addr 10 (by decide)]
    exact mono_read M _ _ (h.rx (j+1) (by omega))
  · intro j hj
    rw [addr 12 (by decide)]
    exact mono_read M _ _ (h.rw (j+1) (by omega))
  · intro j hj
    rw [outAddr]
    exact (mono_write M _ _).trans (h.outPair (j+1) (by omega))
  · intro j hj
    rw [zAddr]
    exact (mono_write M _ _).trans (h.outZ (j+1) (by omega))
  · intro r hr j hj k hk i hi
    rw [addr r hr,outAddr]
    exact h.separate r hr (j+1) (by omega) (k+1) (by omega) i hi

theorem fast_scalar_suffix_admitted (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n ≤ width.val) (h : FastScalarSuffix width height y src m start n s) :
    FastScalarAdmitted width height y src m start n s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    refine ⟨fast_scalar_suffix_head width height y src m start n s h,h.pc,
      by have := width.isLt; omega,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      exact ih (start+1) (scalarLeft s) (by omega)
        (fast_scalar_suffix_next width height y src m start (n+1) s (by omega) (by omega) h)

/-- The vector suffix covers whole four-pixel blocks in both prepared arrays. -/
structure FastVectorSuffix (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State) : Prop where
  pc : s.pc=0x105cc
  count : s.regs.read 13=BitVec.ofNat 64 (4*n)
  one : s.readVReg128 2=0x3ff00000000000003ff0000000000000
  y : lane64 (s.readVReg128 0) 0=evalFpCvt32To64 (axis32 height.val y.val)
  z : lane64 (s.readVReg128 1) 0=evalFpCvt32To64 0x447a0000
  x : ∀ j<n, ∀ i<4, lane32 (s.mem.read128 (s.regs.read 11+BitVec.ofNat 64 (16*j))) i=
    axis32 width.val (start+4*j+i)
  w : ∀ j<n, ∀ i<4, lane32 (s.mem.read128 (s.regs.read 10+BitVec.ofNat 64 (16*j))) i=
    fastPreW (BitVec.ofNat 16 (src (start+4*j+i)).val) (BitVec.ofNat 16 m.val)
  rx : ∀ j<n, s.mem.canRead (s.regs.read 11+BitVec.ofNat 64 (16*j)) 16=true
  rw : ∀ j<n, s.mem.canRead (s.regs.read 10+BitVec.ofNat 64 (16*j)) 16=true
  out : ∀ j<n, s.mem.canWrite (vBase s+BitVec.ofNat 64 (48*j)) 48=true
  separate : ∀ r : BitVec 5, r=10 ∨ r=11 → ∀ j<n, ∀ k<n, ∀ i<16,
    48 ≤ (s.regs.read r+BitVec.ofNat 64 (16*j)+BitVec.ofNat 64 i-(vBase s+BitVec.ofNat 64 (48*k))).toNat

theorem fast_vector_suffix_head (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (h : FastVectorSuffix width height y src m start (n+1) s) :
    FastVectorHead s width height y src m start := by
  exact ⟨by simpa using h.rw 0 (by omega),
    by simpa using h.rx 0 (by omega),
    by simpa [vBase] using h.out 0 (by omega),
    h.one,h.y,h.z,fun i hi => by simpa using h.x 0 (by omega) i hi,
    fun i hi => by simpa using h.w 0 (by omega) i hi⟩

theorem lane_read32 (m : Memory) (a : BitVec 64) (i : Nat) (hi : i<4) :
    lane32 (m.read128 a) i=m.read32 (a+BitVec.ofNat 64 (4*i)) := by
  have H : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases H with rfl|rfl|rfl|rfl
  all_goals simp only [lane32, getSimdLane, Memory.read128, Memory.read64, Memory.read32, BitVec.add_assoc]
  all_goals bv_decide

private theorem read128_preserved (a b : Memory) (p : BitVec 64)
    (h : ∀ i<16, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) :
    a.read128 p=b.read128 p := by
  unfold Memory.read128 Memory.read64
  simp only [BitVec.add_assoc]
  change a.read8 (p+15#64) ++ a.read8 (p+14#64) ++ a.read8 (p+13#64) ++
    a.read8 (p+12#64) ++ a.read8 (p+11#64) ++ a.read8 (p+10#64) ++ a.read8 (p+9#64) ++
    a.read8 (p+8#64) ++ _ = b.read8 (p+15#64) ++ b.read8 (p+14#64) ++ b.read8 (p+13#64) ++
    b.read8 (p+12#64) ++ b.read8 (p+11#64) ++ b.read8 (p+10#64) ++ b.read8 (p+9#64) ++
    b.read8 (p+8#64) ++ _
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
    h 8 (by decide),h 9 (by decide),h 10 (by decide),h 11 (by decide),
    h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide)]

theorem fast_vector_suffix_next (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+4*(n+1) ≤ width.val) (hn : 0<n)
    (h : FastVectorSuffix width height y src m start (n+1) s) :
    FastVectorSuffix width height y src m (start+4) n (vectorLeft s) := by
  have H := fast_vector_suffix_head width height y src m start n s h
  have F := vector64_iteration_frame s h.pc (vector64_block_frame s H.hw H.hx H.ho)
  have M := vector64_iteration_mono s H.hw H.hx H.ho
  let t := vectorLeft s
  have R (r : BitVec 5) (hr : r=10 ∨ r=11) : t.regs.read r=s.regs.read r+16#64 := by
    rcases hr with e|e <;> subst r
    all_goals change (execWords vector64Iteration s).regs.read _ = _
    all_goals rw [F.regs]; rfl
  have O : vBase t=vBase s+48#64 := by
    change (execWords vector64Iteration s).regs.read 12=_
    rw [F.regs]; rfl
  have addr (r : BitVec 5) (hr : r=10 ∨ r=11) (j : Nat) :
      t.regs.read r+BitVec.ofNat 64 (16*j)=s.regs.read r+BitVec.ofNat 64 (16*(j+1)) := by
    rw [R r hr,show 16#64=BitVec.ofNat 64 16 by rfl,add_offsets,show 16+16*j=16*(j+1) by omega]
  have outAddr (j : Nat) : vBase t+BitVec.ofNat 64 (48*j)=vBase s+BitVec.ofNat 64 (48*(j+1)) := by
    rw [O,show 48#64=BitVec.ofNat 64 48 by rfl,add_offsets,show 48+48*j=48*(j+1) by omega]
  have preserved (r : BitVec 5) (hr : r=10 ∨ r=11) (j : Nat) (hj : j<n) :
      t.mem.read128 (s.regs.read r+BitVec.ofNat 64 (16*(j+1)))=
      s.mem.read128 (s.regs.read r+BitVec.ofNat 64 (16*(j+1))) := by
    apply read128_preserved
    intro i hi
    apply F.other
    simpa only [vBase,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero,show (48#64).toNat=48 by decide] using
      h.separate r hr (j+1) (by omega) 0 (by omega) i hi
  have pc : t.pc=0x105cc := by
    change (execWords vector64Iteration s).pc=_
    rw [F.pc,h.count,ite_eq_right]
    intro e
    have E := congrArg BitVec.toNat e
    have hw := width.isLt
    simp [Nat.mod_eq_of_lt (show 4*(n+1)<2^64 by omega)] at E
    omega
  have count : t.regs.read 13=BitVec.ofNat 64 (4*n) := by
    change (execWords vector64Iteration s).regs.read 13=_
    rw [F.regs]
    change s.regs.read 13-4#64=_
    rw [h.count,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
  refine ⟨pc,count,(F.live 2 (by decide)).trans h.one,
    (congrArg (fun v => lane64 v 0) (F.live 0 (by decide))).trans h.y,
    (congrArg (fun v => lane64 v 0) (F.live 1 (by decide))).trans h.z,?_,?_,?_,?_,?_,?_⟩
  · intro j hj i hi
    rw [addr 11 (by decide),preserved 11 (by decide) j hj,show start+4+4*j+i=start+4*(j+1)+i by omega]
    exact h.x (j+1) (by omega) i hi
  · intro j hj i hi
    rw [addr 10 (by decide),preserved 10 (by decide) j hj,show start+4+4*j+i=start+4*(j+1)+i by omega]
    exact h.w (j+1) (by omega) i hi
  · intro j hj
    rw [addr 11 (by decide)]
    exact mono_read M _ _ (h.rx (j+1) (by omega))
  · intro j hj
    rw [addr 10 (by decide)]
    exact mono_read M _ _ (h.rw (j+1) (by omega))
  · intro j hj
    rw [outAddr]
    exact (mono_write M _ _).trans (h.out (j+1) (by omega))
  · intro r hr j hj k hk i hi
    rw [addr r hr,outAddr]
    exact h.separate r hr (j+1) (by omega) (k+1) (by omega) i hi

theorem fast_vector_suffix_admitted (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+4*n ≤ width.val) (h : FastVectorSuffix width height y src m start n s) :
    FastVectorAdmitted width height y src m start n s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    refine ⟨fast_vector_suffix_head width height y src m start n s h,h.pc,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      exact ih (start+4) (vectorLeft s) (by omega)
        (fast_vector_suffix_next width height y src m start (n+1) s (by omega) (by omega) h)

/-- The vector phase preserves the original ABI pointers, count, rounded prefix
and widened constants needed by the scalar setup, as well as memory permissions. -/
theorem fast_vector_suffix_exit (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+4*n ≤ width.val) (h : FastVectorSuffix width height y src m start n s) :
    let t := runN vectorLeft n s
    (∀ r : BitVec 5, r≠10 → r≠11 → r≠12 → r≠13 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r=0 ∨ r=1 ∨ r=2 → t.readVReg128 r=s.readVReg128 r) ∧
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem ∧
    t.status=s.status ∧ t.pc=(if n=0 then s.pc else 0x10628) ∧
    t.regs.read 13=0 := by
  induction n generalizing start s with
  | zero =>
    exact ⟨fun _ _ _ _ _ => rfl,fun _ _ => rfl,
      NoCompiler.ISA.AArch64.Typed.MemMono.refl _,rfl,rfl,h.count⟩
  | succ n ih =>
    let t := vectorLeft s
    have H := fast_vector_suffix_head width height y src m start n s h
    have F := vector64_iteration_frame s h.pc (vector64_block_frame s H.hw H.hx H.ho)
    have M := vector64_iteration_mono s H.hw H.hx H.ho
    have R (r : BitVec 5) (h10 : r≠10) (h11 : r≠11) (h12 : r≠12) (h13 : r≠13) :
        t.regs.read r=s.regs.read r := by
      change (execWords vector64Iteration s).regs.read r=_
      rw [F.regs]
      change (if r=13 then _ else if r=12 then _ else if r=11 then _ else if r=10 then _ else s.regs.read r)=_
      rw [ite_eq_right h13,ite_eq_right h12,ite_eq_right h11,ite_eq_right h10]
    have C : t.regs.read 13=BitVec.ofNat 64 (4*n) := by
      change (execWords vector64Iteration s).regs.read 13=_
      rw [F.regs]
      change s.regs.read 13-4#64=_
      rw [h.count,Nat.mul_succ,BitVec.ofNat_add]; bv_omega
    cases n with
    | zero =>
      refine ⟨R,F.live,M,F.status,?_,C⟩
      change (execWords vector64Iteration s).pc=_
      rw [F.pc,h.count]
      rfl
    | succ n =>
      have N := fast_vector_suffix_next width height y src m start (n+1) s (by omega) (by omega) h
      have I := ih (start+4) t (by omega) N
      exact ⟨fun r a b c d => (I.1 r a b c d).trans (R r a b c d),
        fun r hr => (I.2.1 r hr).trans (F.live r hr),M.trans I.2.2.1,
        I.2.2.2.1.trans F.status,I.2.2.2.2.1,I.2.2.2.2.2⟩

/-- The scalar phase reaches RET with zero count and preserves the return register. -/
theorem fast_scalar_suffix_exit (width height : Fin 2593) (y : Fin 2592)
    (src : Nat → Fin 65536) (m : Fin 65536) (start n : Nat) (s : Arm64.State)
    (hs : start+n ≤ width.val) (h : FastScalarSuffix width height y src m start n s) :
    let t := runN scalarLeft n s
    (∀ r : BitVec 5, r≠8 → r≠10 → r≠11 → r≠12 → t.regs.read r=s.regs.read r) ∧
    NoCompiler.ISA.AArch64.Typed.MemMono s.mem t.mem ∧
    t.status=s.status ∧ t.pc=(if n=0 then s.pc else 0x10684) ∧ t.regs.read 8=0 := by
  induction n generalizing start s with
  | zero =>
    exact ⟨fun _ _ _ _ _ => rfl,NoCompiler.ISA.AArch64.Typed.MemMono.refl _,rfl,rfl,h.count⟩
  | succ n ih =>
    let t := scalarLeft s
    have H := fast_scalar_suffix_head width height y src m start n s h
    have F := scalar64_iteration_frame s h.pc (scalar64_block_frame s H.hw H.hx H.ho0 H.ho1)
    have M := scalar64_iteration_mono s H.hw H.hx H.ho0 H.ho1
    have R (r : BitVec 5) (h8 : r≠8) (h10 : r≠10) (h11 : r≠11) (h12 : r≠12) :
        t.regs.read r=s.regs.read r := by
      change (execWords scalar64Iteration s).regs.read r=_
      rw [F.regs]
      change (if r=8 then _ else if r=11 then _ else if r=10 then _ else if r=12 then _ else s.regs.read r)=_
      rw [ite_eq_right h8,ite_eq_right h11,ite_eq_right h10,ite_eq_right h12]
    have C : t.regs.read 8=BitVec.ofNat 64 n := by
      change (execWords scalar64Iteration s).regs.read 8=_
      rw [F.regs]
      change s.regs.read 8-1#64=_
      rw [h.count,BitVec.ofNat_add]; bv_omega
    cases n with
    | zero =>
      refine ⟨R,M,F.status,?_,C⟩
      change (execWords scalar64Iteration s).pc=_
      rw [F.pc,h.count]; rfl
    | succ n =>
      have N := fast_scalar_suffix_next width height y src m start (n+1) s (by omega) (by omega) h
      have I := ih (start+1) t (by omega) N
      exact ⟨fun r a b c d => (I.1 r a b c d).trans (R r a b c d),M.trans I.2.1,
        I.2.2.1.trans F.status,I.2.2.2.1,I.2.2.2.2⟩

theorem fast_vector_trace (width height : Fin 2593) (y : Fin 2592) (src : Nat → Fin 65536) (m : Fin 65536)
    (start n : Nat) (s : Arm64.State) (h : FastVectorAdmitted width height y src m start n s) :
    ExactTrace vectorLeft vBase 12 n (fastPreWord width height y m src start) s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    refine ⟨fast_vector_exact_step s width height y src m start h.1 h.2.1,?_⟩
    have he : (fun j => fastPreWord width height y m src start (j+12)) = fastPreWord width height y m src (start+4) := by
      funext j
      unfold fastPreWord
      rw [show start+(j+12)/3=start+4+j/3 by omega,show (j+12)%3=j%3 by omega]
    rw [he]
    exact ih (start+4) (vectorLeft s) h.2.2

theorem fast_scalar_trace (width height : Fin 2593) (y : Fin 2592) (src : Nat → Fin 65536) (m : Fin 65536)
    (start n : Nat) (s : Arm64.State) (h : FastScalarAdmitted width height y src m start n s) :
    ExactTrace scalarLeft sBase 3 n (fastPreWord width height y m src start) s := by
  induction n generalizing start s with
  | zero => trivial
  | succ n ih =>
    refine ⟨fast_scalar_exact_step s width height y src m start h.1 h.2.1 h.2.2.1,?_⟩
    have he : (fun j => fastPreWord width height y m src start (j+3)) = fastPreWord width height y m src (start+1) := by
      funext j
      unfold fastPreWord
      rw [show start+(j+3)/3=start+1+j/3 by omega,show (j+3)%3=j%3 by omega]
    rw [he]
    exact ih (start+1) (scalarLeft s) h.2.2.2

/-- Exact specialized row composition, at its actual vector and scalar
phase heads. The caller's admitted placeholder array is the reference until
fallback overwrites its rejected pixels. -/
theorem fast_row_phases (width height : Fin 2593) (y : Fin 2592) (src : Nat → Fin 65536) (m : Fin 65536)
    (g n : Nat) (a c : Arm64.State) (hsize : 4*g+n=width.val)
    (hv : FastVectorAdmitted width height y src m 0 g a)
    (hs : FastScalarAdmitted width height y src m (4*g) n c)
    (hm : c.mem = (runN vectorLeft g a).mem)
    (hb : sBase c = vBase a+BitVec.ofNat 64 (48*g)) :
    let f := runN scalarLeft n c
    (∀ j < 3*width.val, f.mem.read32 (vBase a+BitVec.ofNat 64 (4*j)) = fastPreWord width height y m src 0 j) ∧
    (∀ p, 12*width.val ≤ (p-vBase a).toNat → f.mem.read8 p = a.mem.read8 p) := by
  have V := exact_phase vectorLeft vBase 12 g _ a (by have := width.isLt; omega)
    (fast_vector_trace width height y src m 0 g a hv)
  have S := exact_phase scalarLeft sBase 3 n _ c (by have := width.isLt; omega)
    (fast_scalar_trace width height y src m (4*g) n c hs)
  have hr : fastPreWord width height y m src (4*g) = fun j => fastPreWord width height y m src 0 (12*g+j) := by
    funext j
    unfold fastPreWord
    rw [show 4*g+j/3=0+(12*g+j)/3 by omega,show (12*g+j)%3=j%3 by omega]
  rw [hr] at S
  have H := exact_phase_join vBase sBase 12 3 g n _ _ _ _ _ V S hm hb (by have := width.isLt; omega)
  exact ⟨fun j hj => H.1 j (by omega),fun p hp => H.2 p (by omega)⟩

end StereoApprox.Canonical
