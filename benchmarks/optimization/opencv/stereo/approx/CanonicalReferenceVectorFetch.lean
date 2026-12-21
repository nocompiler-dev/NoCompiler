import CanonicalVectorRun
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def VectorPreStoreFrame (s t : State) (n : Nat) : Prop :=
  t.mem=s.mem ∧ t.sp=s.sp ∧ t.regs=s.regs ∧ t.status=s.status ∧
    t.pc=s.pc+BitVec.ofNat 64 (4*n)

private theorem reference_vector_arith_word (w : BitVec 32)
    (hw : w∈(standardVectorWords.drop 3).take 46) (s : State)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+160#64) 16=true)
    (h1 : s.mem.canRead (s.sp+176#64) 16=true)
    (hm : s.mem.canRead (s.sp+144#64) 16=true) :
    VectorPreStoreFrame s (execWords [w] s) 1 := by
  rw [show (standardVectorWords.drop 3).take 46=[0x6f00e40f,0x6f00e40a,0x6f00e40b,0x0e6179ce,0x6f00e409,0x4fd511a9,0x4fc111af,0x4fd613e9,0x4fd711c9,0x4fc511aa,0xad456bfb,0x4e69d769,0x4fc213ef,0x4fd111ab,0x6f03f60d,0x4fd213eb,0x6e69fda9,0x4fc613ea,0x4fd311cb,0x4e6bd74b,0x4fc711ca,0x4e6ad7aa,0x0e61696b,0x4fc311cf,0x4e6fd7cd,0x0e6169ad,0x0e61694a,0x0e61796b,0x4e080e0f,0x3dc027fa,0x6efad5ce,0x0e61794a,0x0e6179ad,0x6e6bdd2b,0x6e6ee5ee,0x0e61696b,0x0e040e2f,0x6e2059ce,0x0ea129ce,0x6e6ddd2d,0x6e6add29,0x0f00044a,0x0eae1ddc,0x2e6f1d7c,0x0e61693b,0x0e6169ba] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | skip
  · change VectorPreStoreFrame s (execWords vectorTranslationWords s) 1
    rw [vector_translation_load s ha h0 h1]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [vector_minimum_load s ha hm]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem reference_vector_arith_frame (ws : List (BitVec 32)) (s : State)
    (hw : ∀ w∈ws, w∈(standardVectorWords.drop 3).take 46)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+160#64) 16=true)
    (h1 : s.mem.canRead (s.sp+176#64) 16=true)
    (hm : s.mem.canRead (s.sp+144#64) 16=true) :
    VectorPreStoreFrame s (execWords ws s) ws.length := by
  induction ws generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  | cons w ws ih =>
    let q := execWords [w] s
    have A := reference_vector_arith_word w (hw w (by simp)) s ha h0 h1 hm
    have B := ih q (fun w hw' => hw w (by simp [hw']))
      (by unfold State.spAligned; rw [A.2.1]; exact ha)
      (by rw [A.1,A.2.1]; exact h0)
      (by rw [A.1,A.2.1]; exact h1)
      (by rw [A.1,A.2.1]; exact hm)
    change VectorPreStoreFrame s (execWords ws q) (ws.length+1)
    refine ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans A.2.2.1,
      B.2.2.2.1.trans A.2.2.2.1,B.2.2.2.2.trans ?_⟩
    rw [A.2.2.2.2,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega

/-- Actual reference vector prefixes through the last arithmetic instruction,
before the interleaved output store. All stack loads are checked. -/
theorem reference_vector_prefix_frame (s : State)
    (input : s.mem.canRead (s.regs.read 10) 8=true)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+160#64) 16=true)
    (h1 : s.mem.canRead (s.sp+176#64) 16=true)
    (hm : s.mem.canRead (s.sp+144#64) 16=true) (j : Fin 50) :
    let t := execWords (standardVectorWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) ∧
    t.regs.read 11=s.regs.read 11 := by
  by_cases hj : j.val<3
  · have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases J with J|J|J
    all_goals dsimp only; rw [J]
    · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega,rfl⟩
  · let a := execWords vectorInputWords s
    let ws := ((standardVectorWords.drop 3).take 46).take (j.val-3)
    have A := vector_input_effect s input
    have AF := vector_input_frame s input
    have L : ws.length=j.val-3 := by unfold ws; simp [standardVectorWords]; have := j.isLt; omega
    have E : standardVectorWords.take j.val=vectorInputWords++ws := by
      have J : j.val=3+(j.val-3) := by omega
      conv => lhs; rw [J]
      unfold vectorInputWords ws
      rw [List.take_add]
      rw [List.take_take]
      congr 2
      have := j.isLt
      omega
    have B := reference_vector_arith_frame ws a (fun w hw => List.mem_of_mem_take hw)
      (by unfold State.spAligned; rw [AF.1]; exact ha)
      (by rw [A.2.2.2.1,AF.1]; exact h0)
      (by rw [A.2.2.2.1,AF.1]; exact h1)
      (by rw [A.2.2.2.1,AF.1]; exact hm)
    dsimp only
    rw [E,exec_append]
    refine ⟨B.1.trans A.2.2.2.1,B.2.2.2.1.trans A.2.2.2.2,B.2.2.2.2.trans ?_,?_⟩
    · rw [AF.2.1,L]
      have J : 4*j.val=12+4*(j.val-3) := by omega
      rw [J,BitVec.ofNat_add]
      bv_omega
    · rw [B.2.2.1,A.2.2.1]; rfl

def StandardVectorCode (s : State) : Prop :=
  ∀ j : Fin 53, s.mem.read32 (0x15838c#64+BitVec.ofNat 64 (4*j.val)) =
    standardVectorWords[j.val]'(by simp [standardVectorWords]) ∧
    s.mem.canExec (0x15838c#64+BitVec.ofNat 64 (4*j.val)) 4=true

def StandardVectorCodeSeparated (s : State) (n : Nat) : Prop :=
  ∀ k<n, ∀ j : Fin 53, ∀ i<4, 24≤
    (0x15838c#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (standardVectorBase s+BitVec.ofNat 64 (24*k))).toNat

private theorem vector_code_transport (s t : State) (code : StandardVectorCode s)
    (M : Typed.MemMono s.mem t.mem)
    (F : ∀ p, 24≤(p-standardVectorBase s).toNat → t.mem.read8 p=s.mem.read8 p)
    (sep : StandardVectorCodeSeparated s 1) : StandardVectorCode t := by
  intro j
  let p := 0x15838c#64+BitVec.ofNat 64 (4*j.val)
  have R := read32_preserved t.mem s.mem p (fun i hi => F (p+BitVec.ofNat 64 i)
    (by simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep 0 (by decide) j i hi))
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) M.1 p 4
  exact ⟨R.trans (code j).1,X.trans (code j).2⟩

private theorem reference_vector_control_prefix (s : State) (j : Fin 3) :
    let t := execWords (standardVectorControl.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases J with J|J|J
  all_goals dsimp only; rw [J]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; bv_omega
  · change s.pc+4#64=_; bv_omega
  · change s.pc+4#64+4#64=_; bv_omega

theorem standard_vector_iteration_fetch (s : State) (width height : Fin 2593)
    (x y : Fin 2592) (src : Nat → Fin 65536) (m : Fin 65536)
    (h : StandardVectorHead s width height x y src m) (hx : x.val+1<width.val)
    (pc : s.pc=0x15838c) (hr : s.status=.Running) (code : StandardVectorCode s)
    (sep : StandardVectorCodeSeparated s 1) : FetchTrace standardVectorWords s := by
  let b := execWords standardVectorBlock s
  have B := standard_vector_block_pixel s width height x y src m h hx
  have M := standard_vector_block_mono s width height x y src m h
  have BC := vector_code_transport s b code M B.2.2.2.2.2.2 sep
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 53 := ⟨j.val,by simpa [standardVectorWords] using j.isLt⟩
  let t := execWords (standardVectorWords.take j.val) s
  have Q : (t.mem=s.mem ∨ t.mem=b.mem) ∧ t.status=s.status ∧
      t.pc=0x15838c#64+BitVec.ofNat 64 (4*k.val) := by
    by_cases hk : k.val<50
    · have F := reference_vector_prefix_frame s h.inputReadable h.spAligned h.wReadable h.zReadable h.minimumReadable ⟨k.val,hk⟩
      exact ⟨Or.inl F.1,F.2.1,F.2.2.1.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*k.val)) pc)⟩
    · let q : Fin 3 := ⟨k.val-50,by have := k.isLt; omega⟩
      have E : t=execWords (standardVectorControl.take q.val) b := by
        have J : k.val=50+q.val := by change k.val=50+(k.val-50); omega
        have K : q.val=0 ∨ q.val=1 ∨ q.val=2 := by have := q.isLt; omega
        unfold t b
        change execWords (standardVectorWords.take k.val) s=_
        rw [J,← exec_append]
        rcases K with K|K|K <;> rw [K] <;> rfl
      have F := reference_vector_control_prefix b q
      have P : b.pc+BitVec.ofNat 64 (4*q.val)=0x15838c#64+BitVec.ofNat 64 (4*k.val) := by
        have J : 4*k.val=200+4*q.val := by change 4*k.val=200+4*(k.val-50); omega
        rw [B.2.2.2.1,pc,J,BitVec.ofNat_add]
        bv_omega
      rw [E]
      exact ⟨Or.inr F.1,F.2.1.trans B.2.2.1,F.2.2.trans P⟩
  have D : ∀ k : Fin 53, (Arm64.decode (standardVectorWords[k.val]'(by simp [standardVectorWords]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,Q.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (standardVectorWords[k.val]'(by simp [standardVectorWords])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [Q.2.2]
    have P : ∀ k : Fin 53, (0x15838c#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact P k
  · change t.mem.canExec t.pc 4=true
    rw [Q.2.2]
    rcases Q.1 with E|E
    · rw [E]; exact (code k).2
    · rw [E]; exact (BC k).2
  · change t.mem.read32 t.pc=_
    rw [Q.2.2]
    rcases Q.1 with E|E
    · rw [E]; exact (code k).1
    · rw [E]; exact (BC k).1

theorem standard_vector_suffix_reach (width height : Fin 2593) (y : Fin 2592)
    (m : Fin 65536) (src : Nat → Fin 65536) (start n : Nat) (s : State)
    (hs : start+2*n≤width.val) (h : StandardVectorSuffix width height y m src start n s)
    (hr : s.status=.Running) (code : StandardVectorCode s) (sep : StandardVectorCodeSeparated s n) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN standardVectorStep n s) s := by
  induction n generalizing start s with
  | zero => exact .done rfl
  | succ n ih =>
    have hx : start<2592 := by have := width.isLt; omega
    have hx2 : start+1<width.val := by omega
    have H := standard_vector_suffix_head width height y m src start n s hx h
    have S : StandardVectorCodeSeparated s 1 := by
      intro k hk j i hi
      exact sep k (by omega) j i hi
    have R := fetched_trace standardVectorWords s
      (standard_vector_iteration_fetch s width height ⟨start,hx⟩ y src m H hx2 h.pc hr code S)
    cases n with
    | zero => exact R
    | succ n =>
      let t := standardVectorStep s
      have F := vector_iteration_pixel s width height ⟨start,hx⟩ y src m H hx2 h.pc
      have M := vector_iteration_mono s width height ⟨start,hx⟩ y src m H hx2
      have C := vector_code_transport s t code M F.2.2.2.2.2 S
      have O : standardVectorBase t=standardVectorBase s+24#64 := by
        change (execWords standardVectorWords s).regs.read 11=_
        rw [F.2.1]; rfl
      have T : StandardVectorCodeSeparated t (n+1) := by
        intro k hk j i hi
        have E : standardVectorBase t+BitVec.ofNat 64 (24*k)=
            standardVectorBase s+BitVec.ofNat 64 (24*(k+1)) := by
          rw [O,show 24#64=BitVec.ofNat 64 24 by rfl,add_offsets,show 24+24*k=24*(k+1) by omega]
        rw [E]
        exact sep (k+1) (by omega) j i hi
      have N := standard_vector_suffix_next width height y m src start (n+1) s (by omega) (by omega) h
      apply Core.Reach.trans R
      intro u hu
      subst u
      exact ih (start+2) t (by omega) N (F.2.2.1.trans hr) C T

#print axioms standard_vector_suffix_reach
end StereoApprox.Canonical
