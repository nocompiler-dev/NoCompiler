import CanonicalRun
import CanonicalFetched

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def SequentialFrame (s t : State) (n : Nat) : Prop :=
  t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*n) ∧ t.regs=s.regs

private theorem sequential_frame_words (ws : List (BitVec 32)) (s : State)
    (h : ∀ w ∈ ws, ∀ q, SequentialFrame q (execWords [w] q) 1) :
    SequentialFrame s (execWords ws s) ws.length := by
  induction ws generalizing s with
  | nil => exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,rfl⟩
  | cons w ws ih =>
    let q := execWords [w] s
    have A := h w (by simp) s
    have B := ih q (fun v hv r => h v (by simp [hv]) r)
    change SequentialFrame s (execWords ws q) (ws.length+1)
    refine ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans ?_,B.2.2.2.trans A.2.2.2⟩
    rw [A.2.2.1,Nat.mul_succ,BitVec.ofNat_add]
    bv_omega

private theorem standard_scalar_pure_word (w : BitVec 32)
    (hw : w∈(standardScalarWords.drop 1).take 34) (s : State) :
    SequentialFrame s (execWords [w] s) 1 := by
  rw [show (standardScalarWords.drop 1).take 34=[
    0x1e22c35a,0x1e63015b,0x1f5b203c,0x1f40705c,0x1f5b20bd,0x1f5a707c,0x1f4074dd,
    0x1f5b223e,0x1f5a74fd,0x1f407a5e,0x1f5a7a7e,0x1e7c289c,0x1f5b22bb,0x1f406edb,
    0x1e7d2a1d,0x1f5a6efb,0x1e7b2b1b,0x1e7e2a9e,0x1e62439c,0x1e6243bd,0x1e6243de,
    0x1e7b193b,0x1e22c39c,0x1e7c0b7c,0x1e22c3bd,0x1e7d0b7d,0x1e62439c,0x1e22c3de,
    0x1e7e0b7b,0x1e62437b,0x7ef9d75a,0x9e67021e,0x1e6243bd,0x1e7e2340] by decide] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst w <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem standard_scalar_load_frame (s : State)
    (h : s.mem.canRead (scalarInputAddr s) 4=true) :
    SequentialFrame s (execWords [0xbc6a793a] s) 1 := by
  have E : execWords [0xbc6a793a] s=(s.writeVReg32 26 (s.mem.read32 (scalarInputAddr s))).advancePC := by
    change (if !(s.mem.canRead (scalarInputAddr s) 4) then s.setStatus (.Exception "permission fault") else
      (s.writeVReg32 26 (s.mem.read32 (scalarInputAddr s))).advancePC)=_
    simp [h]
  rw [E]; exact ⟨rfl,rfl,rfl,rfl⟩

/-- Every measured scalar prefix before the first output store. -/
theorem standard_scalar_prefix_frame (s : State) (h : s.mem.canRead (scalarInputAddr s) 4=true)
    (j : Fin 36) : SequentialFrame s (execWords (standardScalarWords.take j.val) s) j.val := by
  by_cases hz : j.val=0
  · rw [hz]; exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega,rfl⟩
  · let a := execWords [0xbc6a793a] s
    let ws := ((standardScalarWords.drop 1).take 34).take (j.val-1)
    have L : ws.length=j.val-1 := by
      unfold ws
      simp [standardScalarWords]
      have := j.isLt
      omega
    have E : standardScalarWords.take j.val=[0xbc6a793a]++ws := by
      have J : j.val=1+(j.val-1) := by omega
      conv => lhs; rw [J]
      change (0xbc6a793a :: standardScalarWords.drop 1).take (1+(j.val-1))=_
      simp only [Nat.one_add,List.take_succ_cons,List.singleton_append]
      unfold ws
      rw [List.take_take]
      congr 2
      have := j.isLt
      omega
    have A := standard_scalar_load_frame s h
    have B := sequential_frame_words ws a (fun w hw q => standard_scalar_pure_word w (List.mem_of_mem_take hw) q)
    rw [E,exec_append]
    refine ⟨B.1.trans A.1,B.2.1.trans A.2.1,B.2.2.1.trans ?_,B.2.2.2.trans A.2.2.2⟩
    rw [A.2.2.1,L]
    have J : 4*j.val=4+4*(j.val-1) := by omega
    rw [J,BitVec.ofNat_add]
    bv_omega

def StandardScalarCode (s : State) : Prop :=
  ∀ j : Fin 43, s.mem.read32 (0x1581c0#64+BitVec.ofNat 64 (4*j.val)) =
    standardScalarWords[j.val]'(by simp [standardScalarWords]) ∧
    s.mem.canExec (0x1581c0#64+BitVec.ofNat 64 (4*j.val)) 4=true

def StandardScalarCodeSeparated (s : State) (n : Nat) : Prop :=
  ∀ k<n, ∀ j : Fin 43, ∀ i<4, 12≤
    (0x1581c0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
      (scalarOutBase s+BitVec.ofNat 64 (12*k))).toNat

private theorem scalar_code_transport (s t : State) (code : StandardScalarCode s)
    (mono : Typed.MemMono s.mem t.mem)
    (frame : ∀ p, 12≤(p-scalarOutBase s).toNat → t.mem.read8 p=s.mem.read8 p)
    (sep : StandardScalarCodeSeparated s 1) : StandardScalarCode t := by
  intro j
  let p := 0x1581c0#64+BitVec.ofNat 64 (4*j.val)
  have R := read32_preserved t.mem s.mem p (fun i hi => frame (p+BitVec.ofNat 64 i)
    (by simpa only [Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep 0 (by decide) j i hi))
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) mono.1 p 4
  exact ⟨R.trans (code j).1,X.trans (code j).2⟩

private theorem scalar_control_prefix_frame (s : State) (j : Fin 4) :
    let t := execWords (standardScalarControl.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]; refine ⟨rfl,rfl,?_⟩
  · change s.pc=_; bv_omega
  · change s.pc+4#64=_; bv_omega
  · change s.pc+4#64+4#64=_; bv_omega
  · change s.pc+4#64+4#64+4#64=_; bv_omega

theorem standard_scalar_iteration_fetch (s : State) (width height : Fin 2593)
    (x y : Fin 2592) (d m : Fin 65536) (h : StandardScalarHead s width height x y d m)
    (pc : s.pc=0x1581c0) (hr : s.status=.Running) (code : StandardScalarCode s)
    (sep : StandardScalarCodeSeparated s 1) :
    FetchTrace standardScalarWords s := by
  let a := execWords (standardScalarWords.take 35) s
  let b := execWords standardScalarBlock s
  have A := standard_scalar_prefix_frame s h.inputReadable ⟨35,by decide⟩
  have AB : scalarOutBase a=scalarOutBase s := congrArg (fun r : RegFile => r.read 11+(-4#64)) A.2.2.2
  have AR : a.regs.read 11=s.regs.read 11 := congrArg (fun r : RegFile => r.read 11) A.2.2.2
  have H0 : a.mem.canWrite (scalarOutBase a) 4=true := by rw [A.1,AB]; exact h.outX
  have H1 : a.mem.canWrite (a.regs.read 11) 4=true := by rw [A.1,AR]; exact h.outY
  have H2 : a.mem.canWrite (a.regs.read 11+4#64) 4=true := by rw [A.1,AR]; exact h.outZ
  have B := standard_scalar_block_pixel s width height x y d m h
  have Store := standard_scalar_store_effect a H0 H1 H2
  have BE : b=execWords standardScalarStoreWords a := by unfold b a; rw [← exec_append]; rfl
  have BM : b.mem=standardStored a := (congrArg State.mem BE).trans Store.1
  have MonoA : Typed.MemMono s.mem a.mem := by rw [A.1]; exact Typed.MemMono.refl _
  have MonoB : Typed.MemMono s.mem b.mem := by
    have M : Typed.MemMono a.mem b.mem := by rw [BM]; exact standard_stored_mono a
    exact MonoA.trans M
  have BC := scalar_code_transport s b code MonoB B.2.2.2.2 sep
  let pair := a.setMem (standardPairStored a)
  have PairMono : Typed.MemMono s.mem pair.mem := MonoA.trans (standard_pair_stored_mono a)
  have PairFrame : ∀ p, 12≤(p-scalarOutBase s).toNat → pair.mem.read8 p=s.mem.read8 p := by
    intro p hp
    exact (standard_pair_stored_other a p (by rw [AB]; exact hp)).trans
      (congrArg (fun mem : Memory => mem.read8 p) A.1)
  have PairCode := scalar_code_transport s pair code PairMono PairFrame sep
  apply fetch_trace_of_prefixes
  intro j
  let k : Fin 43 := ⟨j.val,by simpa [standardScalarWords] using j.isLt⟩
  let t := execWords (standardScalarWords.take j.val) s
  have Q : (t.mem=s.mem ∨ t.mem=pair.mem ∨ t.mem=b.mem) ∧ t.status=s.status ∧
      t.pc=0x1581c0#64+BitVec.ofNat 64 (4*k.val) := by
    by_cases hk : k.val≤35
    · have F := standard_scalar_prefix_frame s h.inputReadable ⟨k.val,by omega⟩
      exact ⟨Or.inl F.1,F.2.1,F.2.2.1.trans (congrArg (fun p : BitVec 64 => p+BitVec.ofNat 64 (4*k.val)) pc)⟩
    · by_cases hp : k.val<39
      · let q : Fin 3 := ⟨k.val-36,by omega⟩
        have E : t=execWords (standardScalarStoreWords.take (q.val+1)) a := by
          have J : k.val=35+(q.val+1) := by change k.val=35+(k.val-36+1); omega
          have K : q.val=0 ∨ q.val=1 ∨ q.val=2 := by have := q.isLt; omega
          unfold t a
          change execWords (standardScalarWords.take k.val) s=_
          rw [J,← exec_append]
          rcases K with K|K|K <;> rw [K] <;> rfl
        have F := standard_pair_prefix_frame a H0 H1 q
        have P : a.pc+BitVec.ofNat 64 (4*(q.val+1))=0x1581c0#64+BitVec.ofNat 64 (4*k.val) := by
          have J : 4*k.val=140+4*(q.val+1) := by change 4*k.val=140+4*(k.val-36+1); omega
          rw [A.2.2.1,pc,J,BitVec.ofNat_add]
          bv_omega
        rw [E]
        exact ⟨Or.inr (Or.inl F.1),F.2.1.trans A.2.1,F.2.2.trans P⟩
      · let q : Fin 4 := ⟨k.val-39,by have := k.isLt; omega⟩
        have E : t=execWords (standardScalarControl.take q.val) b := by
          have J : k.val=39+q.val := by change k.val=39+(k.val-39); omega
          have K : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 := by have := q.isLt; omega
          unfold t b
          change execWords (standardScalarWords.take k.val) s=_
          rw [J,← exec_append]
          rcases K with K|K|K|K <;> rw [K] <;> rfl
        have F := scalar_control_prefix_frame b q
        have P : b.pc+BitVec.ofNat 64 (4*q.val)=0x1581c0#64+BitVec.ofNat 64 (4*k.val) := by
          have J : 4*k.val=156+4*q.val := by change 4*k.val=156+4*(k.val-39); omega
          rw [B.2.2.2.1,pc,J,BitVec.ofNat_add]
          bv_omega
        rw [E]
        exact ⟨Or.inr (Or.inr F.1),F.2.1.trans B.2.2.1,F.2.2.trans P⟩
  have D : ∀ k : Fin 43, (Arm64.decode (standardScalarWords[k.val]'(by simp [standardScalarWords]))).isSome=true := by decide
  have H := D k
  refine ⟨?_,Q.2.1.trans hr,?_,?_,?_⟩
  · cases hd : Arm64.decode (standardScalarWords[k.val]'(by simp [standardScalarWords])) with
    | none => simp [hd] at H
    | some i => exact ⟨i,rfl⟩
  · change t.pc.toNat%4=0
    rw [Q.2.2]
    have P : ∀ k : Fin 43, (0x1581c0#64+BitVec.ofNat 64 (4*k.val)).toNat%4=0 := by decide
    exact P k
  · change t.mem.canExec t.pc 4=true
    rw [Q.2.2]
    rcases Q.1 with E|E|E
    · rw [E]; exact (code k).2
    · rw [E]; exact (PairCode k).2
    · rw [E]; exact (BC k).2
  · change t.mem.read32 t.pc=_
    rw [Q.2.2]
    rcases Q.1 with E|E|E
    · rw [E]; exact (code k).1
    · rw [E]; exact (PairCode k).1
    · rw [E]; exact (BC k).1

theorem standard_scalar_suffix_reach (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : State)
    (hs : start+n=width.val) (h : StandardScalarSuffix width height y m src start n s)
    (hr : s.status=.Running) (code : StandardScalarCode s) (sep : StandardScalarCodeSeparated s n) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN standardScalarStep n s) s := by
  induction n generalizing start s with
  | zero => exact .done rfl
  | succ n ih =>
    have hx : start<2592 := by have := width.isLt; omega
    have H := h.head hx
    have S : StandardScalarCodeSeparated s 1 := by
      intro k hk j i hi
      exact sep k (by omega) j i hi
    have R := fetched_trace standardScalarWords s
      (standard_scalar_iteration_fetch s width height ⟨start,hx⟩ y (src start) m H h.pc hr code S)
    cases n with
    | zero => exact R
    | succ n =>
      let t := standardScalarStep s
      have F := scalar_iteration_pixel s width height ⟨start,hx⟩ y (src start) m H h.pc
      have M := scalar_iteration_live s width height ⟨start,hx⟩ y (src start) m H
      have C := scalar_code_transport s t code M.2 F.2.2.2.2 S
      have O : scalarOutBase t=scalarOutBase s+12#64 := by
        have G : t.regs.read 11=s.regs.read 11+12#64 := by
          change (execWords standardScalarWords s).regs.read 11=_
          rw [F.2.1]; rfl
        unfold scalarOutBase
        rw [G]
        bv_omega
      have T : StandardScalarCodeSeparated t (n+1) := by
        intro k hk j i hi
        have E : scalarOutBase t+BitVec.ofNat 64 (12*k)=
            scalarOutBase s+BitVec.ofNat 64 (12*(k+1)) := by
          rw [O,show 12#64=BitVec.ofNat 64 12 by rfl,add_offsets,show 12+12*k=12*(k+1) by omega]
        rw [E]
        exact sep (k+1) (by omega) j i hi
      have N := standard_scalar_suffix_next width height y m src start (n+1) s (by omega) (by omega) h
      apply Core.Reach.trans R
      intro u hu
      subst u
      exact ih (start+1) t (by omega) N (F.2.2.1.trans hr) C T

#print axioms standard_scalar_suffix_reach
end StereoApprox.Canonical
