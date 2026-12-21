import CanonicalCallerWSetupFetch
import CanonicalCallerWDispatchFetch
import CanonicalCallerWFetch
import CanonicalCallerWVectorFetch

namespace StereoApprox.Canonical
open Arm64 NoCompiler NoCompiler.ISA.AArch64 StereoApprox.Row
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure WPreparationCode (s : State) : Prop where
  dispatch : ReferenceSliceCode s 0x1028ba0 callerWDispatchWords
  small : ReferenceSliceCode s 0x1028bac callerWSmallWords
  vectorLoad : ReferenceSliceCode s 0x1028bc0 [0xa9472beb]
  vectorGeometry : ReferenceSliceCode s 0x1028bc4 [0x9b1c296b,0x927d6d2a,0x9100216b]
  vectorSuffix : ReferenceSliceCode s 0x1028bd0 (callerWVectorSetupWords.drop 4)
  vectorLoop : WVectorCode s
  vectorTail : ReferenceSliceCode s 0x1028c70 callerVectorTailWords
  scalarLoad : ReferenceSliceCode s 0x1028c78 [0xa94733eb]
  scalarRest : ReferenceSliceCode s 0x1028c7c (callerScalarSetupWords.drop 1)
  scalarLoop : WCode s

theorem w_preparation_small_reach (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : State) (H : WPreparationInput width m src s) (positive : 0<width.val)
    (small : width.val<8) (hr : s.status=.Running) (code : WPreparationCode s)
    (sep : ∀ k<width.val, ∀ j : Fin 12, ∀ i<4, 4≤
      (0x1028ca0#64+BitVec.ofNat 64 (4*j.val)+BitVec.ofNat 64 i-
        (s.regs.read 23+BitVec.ofNat 64 (4*k))).toNat) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=wPreparation width.val s) s := by
  let d := execWords callerWDispatchWords s
  let a := execWords callerWSmallWords d
  let b := execWords callerScalarSetupWords a
  have D := w_dispatch_frame s H.pc
  have DP : d.pc=0x1028bac := by
    rw [D.2.2.2.2.2.2,H.widthReg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
    exact ite_eq_right (by omega)
  have C := w_prepare_small_cut s d a rfl rfl width m src H small
  obtain ⟨ain,am,ar,r23,r10⟩ := C
  have B := w_scalar_setup_exact m src width.val a ain
  obtain ⟨head,bm,br,base⟩ := B
  have O : wBase b=s.regs.read 23 := by rw [base,r23,r10]; bv_omega
  have n : width.val=width.val-1+1 := by omega
  have K : WLoopHead m src (width.val-1+1) b := by rw [← n]; exact head
  have CS : WCode b := by
    intro j
    rw [bm,am]
    exact code.scalarLoop j
  have S : WCodeSeparated (width.val-1+1) b := by
    intro k hk j i hi
    change 4≤(_-(wBase b+BitVec.ofNat 64 (4*k))).toNat
    rw [O]
    exact sep k (by omega) j i hi
  have RD := w_dispatch_reach s H.pc hr code.dispatch
  have RA := w_small_reach d DP (D.2.2.1.trans hr)
    (reference_slice_mem s d _ _ D.2.1 code.small)
  have RB2 := w_scalar_setup_reach a ain.pc (ar.trans hr) ain.align ain.stack0 ain.stack1
    (reference_slice_mem s a _ _ am code.scalarLoad)
    (reference_slice_mem s a _ _ am code.scalarRest)
  have RC := w_loop_reach m src (width.val-1) b K (by omega) (br.trans (ar.trans hr)) CS S
  apply Core.Reach.trans RD
  intro t ht
  change t=d at ht
  subst t
  apply Core.Reach.trans RA
  intro t ht
  change t=a at ht
  subst t
  apply Core.Reach.trans RB2
  intro t ht
  change t=b at ht
  subst t
  unfold wPreparation
  rw [ite_eq_left small]
  change Core.Reach _ _ (fun t => t=runN wStep width.val b) b
  rw [n]
  exact RC

/-- All executable words are outside the complete denominator array. -/
def WPreparationSeparated (width : Nat) (s : State) : Prop :=
  ∀ p, s.mem.canExec p 4=true → ∀ i<4,
    4*width≤(p+BitVec.ofNat 64 i-s.regs.read 23).toNat

private theorem w_offset_sep (p base : BitVec 64) (total off size : Nat)
    (H : total≤(p-base).toNat) (B : off+size≤total) :
    size≤(p-(base+BitVec.ofNat 64 off)).toNat := by
  have E : p-(base+BitVec.ofNat 64 off)=(p-base)-BitVec.ofNat 64 off := by bv_omega
  rw [E,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have L := (p-base).isLt
  rw [Nat.mod_eq_of_lt (show off<2^64 by omega)]
  omega

private theorem w_preparation_large_reach_cut (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s d q a b : State)
    (de : d=execWords callerWDispatchWords s)
    (qe : q=execWords (callerWVectorSetupWords.take 4) d)
    (ae : a=execWords (callerWVectorSetupWords.drop 4) q)
    (be : b=runN wVectorStep (width.val/8) a)
    (H : WPreparationInput width m src s) (large : 8≤width.val)
    (hr : s.status=.Running) (code : WPreparationCode s) (sep : WPreparationSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=wPreparation width.val s) s := by
  have A0 : a=execWords callerWVectorSetupWords d := by
    rw [ae,qe,← exec_append,List.take_append_drop]
  have D := w_dispatch_frame s H.pc
  rw [← de] at D
  have DP : d.pc=0x1028bc0 := by
    rw [D.2.2.2.2.2.2,H.widthReg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show width.val<2^32 by omega)]
    exact ite_eq_left large
  have dm : d.mem=s.mem := D.2.1
  have dr : d.status=s.status := D.2.2.1
  have dsp : d.sp=s.sp := D.2.2.2.1
  have da : d.spAligned=true := by unfold State.spAligned; rw [dsp]; exact H.align
  have d0 : d.mem.canRead (d.sp+112#64) 8=true := by rw [dm,dsp]; exact H.stack0
  have d1 : d.mem.canRead (d.sp+120#64) 8=true := by rw [dm,dsp]; exact H.stack1
  have Q := w_vector_setup_prefix d DP da d0 d1
  rw [← qe] at Q
  have qm : q.mem=s.mem := Q.2.2.1.trans dm
  have qr : q.status=s.status := Q.2.2.2.1.trans dr
  have qsp : q.sp=s.sp := Q.2.2.2.2.1.trans dsp
  have qa : q.spAligned=true := by unfold State.spAligned; rw [qsp]; exact H.align
  have q0 : q.mem.canRead (q.sp+72#64) 8=true := by rw [qm,qsp]; exact H.stackOutput
  have RD := w_dispatch_reach s H.pc hr code.dispatch
  have RQ := w_vector_setup_prefix_reach d DP (dr.trans hr) da d0 d1
    (reference_slice_mem s d _ _ dm code.vectorLoad) (reference_slice_mem s d _ _ dm code.vectorGeometry)
  have RA := w_vector_setup_suffix_reach q Q.2.2.2.2.2.1 (qr.trans hr) qa q0
    (reference_slice_mem s q _ _ qm code.vectorSuffix)
  have C := w_prepare_vector_cut s d a de A0 width m src H large
  obtain ⟨head,tail,tsep,base,am,ar,count,wide,r23⟩ := C
  let g := width.val/8-1
  have G : width.val/8=g+1 := by omega
  have K : WVectorHead m src (g+1) a := by rw [← G]; exact head
  have bc : b=runN wVectorStep (g+1) a := by rw [← G]; exact be
  have V := w_vector_loop_exact m src g a K
  rw [← bc] at V
  obtain ⟨phase,bpc,bcount,br,bin,bregs,bvec,bmono,bsp⟩ := V
  have VC : WVectorCode a := by
    intro j
    rw [am]
    exact code.vectorLoop j
  have VS : WVectorCodeSeparated a (g+1) := by
    intro k hk j i hi
    rw [base]
    apply w_offset_sep _ _ (4*width.val) (32*k) 32
    · exact sep _ (code.vectorLoop ⟨j.val,by simpa [callerVectorGuardWords] using j.isLt⟩).2 i hi
    · omega
  have RV := w_vector_loop_reach m src g a K (ar.trans hr) VC VS
  have T (p : BitVec 64) (hx : s.mem.canExec p 4=true) :
      b.mem.read32 p=s.mem.read32 p ∧ b.mem.canExec p 4=true := by
    have M : Typed.MemMono s.mem b.mem := by rw [← am]; exact bmono
    have F := read32_preserved b.mem s.mem p (fun i hi =>
      (phase.other _ (by rw [base]; have := sep p hx i hi; omega)).trans (congrArg (fun m : Memory => m.read8 (p+BitVec.ofNat 64 i)) am))
    exact ⟨F,(Adequacy.canExec_congr (m:=s.mem) (m':=b.mem) M.1 p 4).trans hx⟩
  have S (addr : BitVec 64) (ws : List (BitVec 32)) (C : ReferenceSliceCode s addr ws) :
      ReferenceSliceCode b addr ws := by
    intro j
    have E := T _ (C j).2
    exact ⟨E.1.trans (C j).1,E.2⟩
  have RT := w_tail_reach b bpc (br.trans (ar.trans hr)) (S _ _ code.vectorTail)
  apply Core.Reach.trans RD
  intro t ht
  rw [← de] at ht
  subst t
  apply Core.Reach.trans RQ
  intro t ht
  rw [← qe] at ht
  subst t
  apply Core.Reach.trans RA
  intro t ht
  rw [← ae] at ht
  subst t
  apply Core.Reach.trans RV
  intro t ht
  rw [← bc] at ht
  subst t
  unfold wPreparation
  rw [ite_eq_right (by omega : ¬width.val<8),← de,← A0]
  dsimp only
  rw [← be]
  by_cases whole : width.val%8=0
  · rw [ite_eq_left whole]
    exact RT
  · rw [ite_eq_right whole]
    let c := execWords callerVectorTailWords b
    let e := wTailEntry b
    have TT := w_tail_transfer a m src g (width.val%8) K (by rw [← G]; exact tail)
      (by rw [← G]; exact tsep)
    rw [← bc,← G] at TT
    have neq : b.regs.read 10≠b.regs.read 9 := by
      intro eq
      have N := TT.count
      rw [eq,BitVec.sub_self] at N
      have Y := congrArg BitVec.toNat N
      simp [Nat.mod_eq_of_lt (show width.val%8<2^64 by omega)] at Y
      exact whole Y.symm
    have TD := w_vector_tail_dispatch b bpc
    have CP : c.pc=(if b.regs.read 10=b.regs.read 9 then 0x1028cd0 else 0x1028c78) := TD.2.2.2.2.1
    have cp : c.pc=0x1028c78 := CP.trans (ite_eq_right neq)
    have cm : c.mem=b.mem := TD.2.1
    have cr : c.status=b.status := TD.2.2.1
    have csp : c.sp=b.sp := TD.2.2.2.2.2
    have ca : c.spAligned=true := by unfold State.spAligned; rw [csp]; exact TT.align
    have c0 : c.mem.canRead (c.sp+112#64) 8=true := by rw [cm,csp]; exact TT.stack0
    have c1 : c.mem.canRead (c.sp+120#64) 8=true := by rw [cm,csp]; exact TT.stack1
    have RE := w_scalar_setup_reach c cp (cr.trans (br.trans (ar.trans hr))) ca c0 c1
      (reference_slice_mem b c _ _ cm (S _ _ code.scalarLoad))
      (reference_slice_mem b c _ _ cm (S _ _ code.scalarRest))
    have E := w_tail_entry b m (fun j => src (8*(width.val/8)+j)) (width.val%8) TT neq
    have eo : wBase e=s.regs.read 23+BitVec.ofNat 64 (32*(width.val/8)) := by
      have EB : wBase e=b.regs.read 23+(b.regs.read 10 <<< 2) := E.2.2.2
      rw [EB,bregs 23 (by decide) (by decide) (by decide),r23,
        bregs 10 (by decide) (by decide) (by decide),count]
      congr 1
      have SH (k : Nat) : BitVec.ofNat 64 k <<< 2=BitVec.ofNat 64 (k*2^2) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_mod_mod]
      rw [SH]
      congr 1
      omega
    let n := width.val%8-1
    have N : width.val%8=n+1 := by omega
    have EH : WLoopHead m (fun j => src (8*(width.val/8)+j)) (n+1) e := by rw [← N]; exact E.1
    have EC : WCode e := by
      intro j
      have J := T _ (code.scalarLoop j).2
      rw [E.2.1]
      exact ⟨J.1.trans (code.scalarLoop j).1,J.2⟩
    have ES : WCodeSeparated (n+1) e := by
      intro k hk j i hi
      change 4≤(_-(wBase e+BitVec.ofNat 64 (4*k))).toNat
      rw [eo]
      have O : s.regs.read 23+BitVec.ofNat 64 (32*(width.val/8))+BitVec.ofNat 64 (4*k)=
          s.regs.read 23+BitVec.ofNat 64 (32*(width.val/8)+4*k) := by rw [BitVec.ofNat_add,BitVec.add_assoc]
      rw [O]
      apply w_offset_sep _ _ (4*width.val) (32*(width.val/8)+4*k) 4
      · exact sep _ (code.scalarLoop j).2 i hi
      · omega
    have RS := w_loop_reach m (fun j => src (8*(width.val/8)+j)) n e EH (by omega)
      (E.2.2.1.trans (br.trans (ar.trans hr))) EC ES
    apply Core.Reach.trans RT
    intro t ht
    change t=c at ht
    subst t
    apply Core.Reach.trans RE
    intro t ht
    change t=e at ht
    subst t
    rw [N]
    exact RS

#print axioms w_preparation_small_reach
/-- Fetched hardware execution from the measured W width dispatch to the
Y setup for every positive supported row width. -/
theorem w_preparation_reach (width : Fin 2593) (m : Fin 65536) (src : Nat → Fin 65536)
    (s : State) (H : WPreparationInput width m src s) (positive : 0<width.val)
    (hr : s.status=.Running) (code : WPreparationCode s) (sep : WPreparationSeparated width.val s) :
    Core.Reach (HwStep Arm64.noSyscalls) (fun _ => True)
      (fun t => t=wPreparation width.val s) s := by
  by_cases small : width.val<8
  · apply w_preparation_small_reach width m src s H positive small hr code
    intro k hk j i hi
    apply w_offset_sep _ _ (4*width.val) (4*k) 4
    · exact sep _ (code.scalarLoop j).2 i hi
    · omega
  · let d := execWords callerWDispatchWords s
    let q := execWords (callerWVectorSetupWords.take 4) d
    let a := execWords (callerWVectorSetupWords.drop 4) q
    let b := runN wVectorStep (width.val/8) a
    exact w_preparation_large_reach_cut width m src s d q a b rfl rfl rfl rfl H (by omega) hr code sep

#print axioms w_preparation_reach
end StereoApprox.Canonical
