import CanonicalCompose
import CanonicalReferenceDispatchFetch
import CanonicalReferenceVectorEntryFetch
import CanonicalReferenceScalarFetch
import CanonicalReferenceVectorFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def referenceProjectionSlices : List (BitVec 64 × List (BitVec 32)) :=
  [(0x1581a8,standardScalarEntryWords),(0x15835c,standardVectorEntryWords),
   (0x15838c,standardVectorWords),(0x158460,standardVectorExitWords.take 4),
   (0x158470,[0x17ffff4f]),(0x1581ac,standardScalarEntryWords.drop 1),
   (0x1581c0,standardScalarWords)]

def ReferenceProjectionCode (s : State) : Prop :=
  ∀ base ws, (base,ws)∈referenceProjectionSlices → ReferenceSliceCode s base ws

def ReferenceProjectionSeparated (s : State) (width : Nat) : Prop :=
  ∀ base ws, (base,ws)∈referenceProjectionSlices → ∀ j : Fin ws.length, ∀ i<4,
    12*width≤(base+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-s.regs.read 27).toNat

def ReferenceProjectionScratchSeparated (s : State) : Prop :=
  ∀ base ws, (base,ws)∈referenceProjectionSlices → ReferenceScratchCodeSeparated s base ws

private theorem reference_projection_same_mem (s t : State) (hm : t.mem=s.mem)
    (code : ReferenceProjectionCode s) : ReferenceProjectionCode t :=
  fun base ws h => reference_slice_mem s t base ws hm (code base ws h)

private theorem reference_projection_scratch_transport (s t : State)
    (code : ReferenceProjectionCode s) (sep : ReferenceProjectionScratchSeparated s)
    (M : Typed.MemMono s.mem t.mem)
    (F : ∀ p, 48≤(p-(s.sp+144#64)).toNat → t.mem.read8 p=s.mem.read8 p) :
    ReferenceProjectionCode t :=
  fun base ws h => reference_scratch_code_transport s t base ws (code base ws h) (sep base ws h) M F

private theorem reference_projection_output_transport (s t : State) (width : Nat)
    (code : ReferenceProjectionCode s) (sep : ReferenceProjectionSeparated s width)
    (M : Typed.MemMono s.mem t.mem)
    (F : ∀ p, 12*width≤(p-s.regs.read 27).toNat → t.mem.read8 p=s.mem.read8 p) :
    ReferenceProjectionCode t := by
  intro base ws h j
  let p := base+BitVec.ofNat 64 (4*j.val)
  have R := read32_preserved t.mem s.mem p (fun i hi => F (p+BitVec.ofNat 64 i) (sep base ws h j i hi))
  have X := Adequacy.canExec_congr (m:=s.mem) (m':=t.mem) M.1 p 4
  exact ⟨R.trans (code base ws h j).1,X.trans (code base ws h j).2⟩

private theorem outside_reference_subblock (p base : BitVec 64) (size off len : Nat)
    (bound : off+len≤size) (hs : size≤(p-base).toNat) :
    len≤(p-(base+BitVec.ofNat 64 off)).toNat := by
  have B := (p-base).isLt
  have E : p-(base+BitVec.ofNat 64 off)=(p-base)-BitVec.ofNat 64 off := by bv_omega
  rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off<2^64 by omega)]
  omega

private theorem projection_scalar_code (s : State) (code : ReferenceProjectionCode s) : StandardScalarCode s := by
  intro j
  exact code 0x1581c0 standardScalarWords (by decide) ⟨j.val,by simp [standardScalarWords]⟩

private theorem projection_vector_code (s : State) (code : ReferenceProjectionCode s) : StandardVectorCode s := by
  intro j
  exact code 0x15838c standardVectorWords (by decide) ⟨j.val,by simp [standardVectorWords]⟩

theorem reference_scalar_only_reach (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (s : State)
    (hw : 0<width.val) (pc : s.pc=0x1581a8#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m) (one : s.readVReg64 9=0x3ff0000000000000)
    (M : ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (hr : s.status=.Running) (code : ReferenceProjectionCode s) (sep : ReferenceProjectionSeparated s width.val) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=runN standardScalarStep width.val (execWords standardScalarEntryWords s)) s := by
  let a := execWords standardScalarEntryWords s
  have D := standard_short_setup s
  have H := standard_scalar_only_suffix width height y m src s hw pc hwidth Q one M
  have B : scalarOutBase a=s.regs.read 27 := by unfold scalarOutBase; rw [D.2.1]; bv_omega
  have S : StandardScalarCodeSeparated a width.val := by
    intro k hk j i hi
    rw [B]
    exact outside_reference_subblock _ _ (12*width.val) (12*k) 12 (by omega)
      (sep 0x1581c0 standardScalarWords (by decide) ⟨j.val,by simp [standardScalarWords]⟩ i hi)
  have AC := reference_projection_same_mem s a D.2.2.1 code
  have R := fetched_trace standardScalarEntryWords s
    (reference_short_fetch s pc hr (code _ _ (by decide)))
  have AS : a.status=.Running := hr
  apply Core.Reach.trans R
  intro t ht
  subst t
  exact standard_scalar_suffix_reach width height y m src 0 width.val a (by omega) H AS (projection_scalar_code a AC) S

private theorem vector_phase_status_mono (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (start n : Nat) (s : State)
    (h : StandardVectorAdmitted width height y m src start n s) :
    (runN standardVectorStep n s).status=s.status ∧
      Typed.MemMono s.mem (runN standardVectorStep n s).mem := by
  induction n generalizing start s with
  | zero => exact ⟨rfl,Typed.MemMono.refl _⟩
  | succ n ih =>
    obtain ⟨hx,H,hw,pc,_,tail⟩ := h
    have F := vector_iteration_pixel s width height ⟨start,hx⟩ y src m H hw pc
    have M := vector_iteration_mono s width height ⟨start,hx⟩ y src m H hw
    have I := ih (start+2) (standardVectorStep s) tail
    exact ⟨I.1.trans F.2.2.1,M.trans I.2⟩

/-- Complete vector phase from the measured post-stack-store entry, including
loaded-code transport to the vector exit. -/
theorem reference_vector_phase_reach (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g : Nat) (s : State)
    (hs : 2*g≤width.val) (h : StandardVectorSuffix width height y m src 0 g s)
    (base : standardVectorBase s=s.regs.read 27)
    (hr : s.status=.Running) (code : ReferenceProjectionCode s)
    (sep : ReferenceProjectionSeparated s width.val) :
    let b := runN standardVectorStep g s
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True) (fun t => t=b) s ∧
      ReferenceProjectionCode b ∧ b.status=.Running := by
  let b := runN standardVectorStep g s
  have S : StandardVectorCodeSeparated s g := by
    intro k hk j i hi
    rw [base]
    exact outside_reference_subblock _ _ (12*width.val) (24*k) 24 (by omega)
      (sep 0x15838c standardVectorWords (by decide) ⟨j.val,by simp [standardVectorWords]⟩ i hi)
  have R := standard_vector_suffix_reach width height y m src 0 g s (by omega) h hr (projection_vector_code s code) S
  have H := standard_vector_suffix_admitted width height y m src 0 g s (by omega) h
  have P := standard_vector_phase width height y m src 0 g s (by omega) H
  have M := vector_phase_status_mono width height y m src 0 g s H
  have F : ∀ p, 12*width.val≤(p-s.regs.read 27).toNat → b.mem.read8 p=s.mem.read8 p := by
    intro p hp
    exact P.other p (by rw [base]; omega)
  exact ⟨R,reference_projection_output_transport s b width.val code sep M.2 F,M.1.trans hr⟩

private theorem reference_fetch_read64_frame (a b : Memory) (p : BitVec 64)
    (h : ∀ i<8, a.read8 (p+BitVec.ofNat 64 i)=b.read8 (p+BitVec.ofNat 64 i)) : a.read64 p=b.read64 p := by
  unfold Memory.read64
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

private theorem reference_tail_status (s : State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+96#64) 8=true) :
    (execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) s).status=s.status := by
  let a := execWords (standardVectorExitWords.take 4) s
  have A := vector_exit_status s ha hr
  have J (q : State) : (execWords [0x17ffff4f] q).status=q.status := by
    have E : execWords [0x17ffff4f] q=q.setPC (q.pc+(-708#64)) := rfl
    have G (p : BitVec 64) : (q.setPC p).status=q.status := rfl
    exact (congrArg State.status E).trans (G _)
  have T (q : State) : (execWords (standardScalarEntryWords.drop 1) q).status=q.status := rfl
  have E : execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) s=
      execWords (standardScalarEntryWords.drop 1) (execWords [0x17ffff4f] a) := by
    unfold a
    rw [← exec_append,← exec_append]
    rfl
  exact (congrArg State.status E).trans ((T _).trans ((J a).trans A))

theorem reference_vector_from_setup_reach (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : State)
    (hg : 0<g) (hs : 2*g+n=width.val) (pc : s.pc=0x15835c#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (Q : ScalarTailConstants s width height y m) (M : ReferenceVectorEntryMemory s src g)
    (tail : ScalarTailMemory s src g n (s.regs.read 27))
    (sep : ∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat)
    (tailScratch : ∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
      BitVec.ofNat 64 i-(s.sp+144#64)).toNat)
    (hr : s.status=.Running) (code : ReferenceProjectionCode s)
    (outSep : ReferenceProjectionSeparated s width.val) (scratchSep : ReferenceProjectionScratchSeparated s) :
    let a := execWords standardVectorEntryWords s
    let b := runN standardVectorStep g a
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=if n=0 then execWords (standardVectorExitWords.take 4) b
        else runN standardScalarStep n (execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) b)) s := by
  let a := execWords standardVectorEntryWords s
  let b := runN standardVectorStep g a
  have E := reference_vector_entry_effect s M.stackAligned (M.scratchWrite 160 (by decide))
    (M.scratchWrite 176 (by decide)) (M.scratchWrite 144 (by decide)) M.countRead M.indexRead
  change a=referenceVectorEntryModel s at E
  have H := reference_vector_entry_suffix s width height y m src g pc Q M
  obtain ⟨r10,r11,r12,v12,v29,v30,v31,memFrame,spFrame,PC,status,regs,simd⟩ := reference_vector_entry_frame s
  have base : standardVectorBase a=s.regs.read 27 := by unfold standardVectorBase; rw [E]; exact r11
  have baseReg : a.regs.read 27=s.regs.read 27 := by rw [E]; exact regs 27 (by decide) (by decide) (by decide)
  have sp : a.sp=s.sp := by rw [E]; exact spFrame
  have mem : a.mem=referenceVectorStack s := by rw [E]; exact memFrame
  have AS : a.status=.Running := (congrArg State.status E).trans (status.trans hr)
  have widthReg : a.regs.read 28=BitVec.ofNat 64 width.val := by
    rw [E,regs 28 (by decide) (by decide) (by decide),hwidth]
  have R : a.mem.canRead (a.sp+96#64) 8=true := by
    rw [sp,mem]; exact reference_mem_read_mono (reference_vector_stack_mono s) _ _ M.countRead
  have count : a.mem.read64 (a.sp+96#64)=BitVec.ofNat 64 (2*g) := by
    rw [sp,mem]; exact (reference_vector_stack_count s).trans M.count
  have AC := reference_projection_scratch_transport s a code scratchSep
    (show Typed.MemMono s.mem a.mem by rw [mem]; exact reference_vector_stack_mono s)
    (fun p hp => by rw [mem]; exact reference_vector_stack_other s p hp)
  have SA : ReferenceProjectionSeparated a width.val := by
    intro base ws h j i hi
    rw [baseReg]
    exact outSep base ws h j i hi
  have AR := reference_vector_entry_reach s src g M pc hr (code _ _ (by decide)) (scratchSep _ _ (by decide))
  have V := reference_vector_phase_reach width height y m src g a (by omega) H (base.trans baseReg.symm) AS AC SA
  have Adm := standard_vector_suffix_admitted width height y m src 0 g a (by omega) H
  have F := standard_vector_phase_frame width height y m src 0 g a Adm
  have P := standard_vector_phase width height y m src 0 g a (by omega) Adm
  have BP := standard_vector_phase_exit width height y m src 0 g a hg Adm
  have Bsp : b.sp=a.sp := F.2
  have Bh : b.spAligned=true := by unfold State.spAligned; rw [Bsp]; exact H.spAligned
  have BR : b.mem.canRead (b.sp+96#64) 8=true := by
    rw [Bsp]
    exact standard_vector_phase_read width height y m src 0 g a Adm _ _ R
  have BC : b.mem.read64 (b.sp+96#64)=BitVec.ofNat 64 (2*g) := by
    rw [Bsp,← count]
    apply reference_fetch_read64_frame
    intro i hi
    exact P.other _ (by rw [sp,base,show 4*6*g=24*g by omega]; exact sep i hi)
  have BW : b.regs.read 28=BitVec.ofNat 64 width.val :=
    (F.1 28 (by decide) (by decide) (by decide)).trans widthReg
  have EQ : (b.mem.read64 (b.sp+96#64)=b.regs.read 28) ↔ n=0 := by
    rw [BC,BW]
    constructor
    · intro e
      have E := congrArg BitVec.toNat e
      have := width.isLt
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 2*g<2^64 by omega),
        Nat.mod_eq_of_lt (show width.val<2^64 by omega)] at E
      omega
    · intro e
      rw [show 2*g=width.val by omega]
  have Transition := reference_vector_transition_reach b BP V.2.2 Bh BR
    (V.2.1 _ _ (by decide)) (V.2.1 _ _ (by decide)) (V.2.1 _ _ (by decide))
  apply Core.Reach.trans AR
  intro u hu
  change u=a at hu
  subst u
  apply Core.Reach.trans V.1
  intro u hu
  change u=b at hu
  subst u
  by_cases hn : n=0
  · rw [ite_eq_left hn]
    simpa only [ite_eq_left (EQ.mpr hn)] using Transition
  · rw [ite_eq_right hn]
    have TR : Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
        (fun t => t=execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) b) b := by
      simpa only [ite_eq_right (fun e => hn (EQ.mp e))] using Transition
    let c := execWords (standardVectorExitWords++standardScalarEntryWords.drop 1) b
    have T := reference_vector_entry_tail s width height y m src g n Q M tail tailScratch
    have baseA : a.regs.read 27=standardVectorBase a := baseReg.trans base.symm
    have SepA : ∀ i<8, 24*g≤(a.sp+96#64+BitVec.ofNat 64 i-standardVectorBase a).toNat := by rw [sp,base]; exact sep
    have D := standard_vector_scalar_dispatch width height y m src g n a hg (by omega) hs H baseA widthReg R count SepA
    have Head := standard_vector_scalar_suffix width height y m src g n a hg (by omega) hs H baseA widthReg R count SepA T.1 T.2
    have CB : scalarOutBase c=s.regs.read 27+BitVec.ofNat 64 (24*g) := D.2.2.2.trans (by rw [base])
    have S : StandardScalarCodeSeparated c n := by
      intro k hk j i hi
      have E : scalarOutBase c+BitVec.ofNat 64 (12*k)=s.regs.read 27+BitVec.ofNat 64 (24*g+12*k) := by rw [CB,add_offsets]
      rw [E]
      exact outside_reference_subblock _ _ (12*width.val) (24*g+12*k) 12 (by omega)
        (outSep 0x1581c0 standardScalarWords (by decide) ⟨j.val,by simp [standardScalarWords]⟩ i hi)
    have CC := reference_projection_same_mem b c D.2.1 V.2.1
    have CS : c.status=.Running := (reference_tail_status b Bh BR).trans V.2.2
    apply Core.Reach.trans TR
    intro u hu
    change u=c at hu
    subst u
    exact standard_scalar_suffix_reach width height y m src (2*g) n c hs Head CS (projection_scalar_code c CC) S

theorem reference_row_hardware_reach (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : Arm64.State)
    (hw : 0<width.val) (hs : 2*g+n=width.val) (pc : s.pc=0x158158#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (C : ReferenceRowConstants s width height y m)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true)
    (scalar : ¬referenceUsesVector s → ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (vector : referenceUsesVector s → 0<g ∧ ReferenceVectorEntryMemory s src g ∧
      ScalarTailMemory s src g n (s.regs.read 27) ∧
      (∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat) ∧
      (∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(s.sp+144#64)).toNat))
    (hr : s.status=.Running) (dispatchCode : ReferenceDispatchCode s)
    (projectionCode : ReferenceProjectionCode s) (outSep : ReferenceProjectionSeparated s width.val)
    (scratchSep : ReferenceProjectionScratchSeparated s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=referenceRowRun s width.val g n) s := by
  let a := referenceRowDispatch s
  have D := reference_row_dispatch s width height y m pc C hr1 hr2
  obtain ⟨Q,one,mem,sp,regs,P⟩ := D
  have source : a.regs.read 9=s.regs.read 9 := regs 9 (by decide)
  have base : a.regs.read 27=s.regs.read 27 := regs 27 (by decide)
  have widthReg : a.regs.read 28=BitVec.ofNat 64 width.val := (regs 28 (by decide)).trans hwidth
  have R := reference_row_dispatch_reach s width height y m pc hr C hr1 hr2 dispatchCode
  have AC := reference_projection_same_mem s a mem projectionCode
  have AO : ReferenceProjectionSeparated a width.val := by
    intro b ws h j i hi; rw [base]; exact outSep b ws h j i hi
  have AS : ReferenceProjectionScratchSeparated a := by
    intro b ws h j i hi; rw [sp]; exact scratchSep b ws h j i hi
  change a.pc=(if referenceUsesVector s then 0x15835c#64 else 0x1581a8#64) at P
  apply Core.Reach.trans R.1
  intro t ht
  change t=a at ht
  subst t
  by_cases hv : referenceUsesVector s
  · have apc : a.pc=0x15835c#64 := by rw [P,ite_eq_left hv]
    obtain ⟨hg,M,T,sep,tailScratch⟩ := vector hv
    have MA := reference_vector_entry_memory_frame s a src g M mem sp source base
    have TA : ScalarTailMemory a src g n (a.regs.read 27) := by
      rw [base]
      exact reference_scalar_tail_memory_frame s a src g n _ T mem source
    have SA : ∀ i<8, 24*g≤(a.sp+96#64+BitVec.ofNat 64 i-a.regs.read 27).toNat := by rw [sp,base]; exact sep
    have TS : ∀ j<n, ∀ i<4, 48≤(a.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(a.sp+144#64)).toNat := by rw [source,sp]; exact tailScratch
    have ne : a.pc≠0x1581a8#64 := by rw [apc]; decide
    dsimp only [referenceRowRun]
    rw [ite_eq_right ne]
    exact reference_vector_from_setup_reach width height y m src g n a hg hs apc widthReg Q MA TA SA TS
      (R.2.trans hr) AC AO AS
  · have apc : a.pc=0x1581a8#64 := by rw [P,ite_eq_right hv]
    have T : ScalarTailMemory a src 0 width.val (a.regs.read 27) := by
      rw [base]
      exact reference_scalar_tail_memory_frame s a src 0 width.val _ (scalar hv) mem source
    dsimp only [referenceRowRun]
    rw [ite_eq_left apc]
    exact reference_scalar_only_reach width height y m src a hw apc widthReg Q one T (R.2.trans hr) AC AO

theorem reference_row_hardware_exact (width height : Fin 2593) (y : Fin 2592) (m : Fin 65536)
    (src : Nat → Fin 65536) (g n : Nat) (s : Arm64.State)
    (hw : 0<width.val) (hs : 2*g+n=width.val) (pc : s.pc=0x158158#64)
    (hwidth : s.regs.read 28=BitVec.ofNat 64 width.val)
    (C : ReferenceRowConstants s width height y m)
    (hr1 : s.mem.canRead (s.sp+104#64) 8=true)
    (hr2 : s.mem.canRead (s.sp+88#64) 8=true)
    (scalar : ¬referenceUsesVector s → ScalarTailMemory s src 0 width.val (s.regs.read 27))
    (vector : referenceUsesVector s → 0<g ∧ ReferenceVectorEntryMemory s src g ∧
      ScalarTailMemory s src g n (s.regs.read 27) ∧
      (∀ i<8, 24*g≤(s.sp+96#64+BitVec.ofNat 64 i-s.regs.read 27).toNat) ∧
      (∀ j<n, ∀ i<4, 48≤(s.regs.read 9+BitVec.ofNat 64 (4*(2*g+j))+
        BitVec.ofNat 64 i-(s.sp+144#64)).toNat))
    (hr : s.status=.Running) (dispatchCode : ReferenceDispatchCode s)
    (projectionCode : ReferenceProjectionCode s) (outSep : ReferenceProjectionSeparated s width.val)
    (scratchSep : ReferenceProjectionScratchSeparated s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => (∀ j<3*width.val, t.mem.read32 (s.regs.read 27+BitVec.ofNat 64 (4*j))=
        rowWord width height y m src 0 j) ∧
        (∀ p, 12*width.val≤(p-s.regs.read 27).toNat →
          48≤(p-(s.sp+144#64)).toNat → t.mem.read8 p=s.mem.read8 p) ∧
        t.pc=0x15826c) s := by
  apply Core.Reach.mono _ (reference_row_hardware_reach width height y m src g n s hw hs pc hwidth C hr1 hr2
    scalar vector hr dispatchCode projectionCode outSep scratchSep)
  intro t ht
  rw [ht]
  exact reference_row_from_dispatch width height y m src g n s hw hs pc hwidth C hr1 hr2 scalar vector

#print axioms reference_row_hardware_exact
#print axioms reference_row_hardware_reach
end StereoApprox.Canonical
