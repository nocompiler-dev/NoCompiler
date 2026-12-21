import CanonicalCallerReturn

namespace StereoApprox.Canonical
open Arm64 StereoApprox.Row
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Reload the actual Mat column count after returning from the row kernel
and branch to the common fallback setup. -/
theorem caller_return_width (s : Arm64.State) (pc : s.pc=0x1028d40#64)
    (hr : s.mem.canRead (s.regs.read 22+12#64) 4=true) :
    let t := execWords callerReturnWords s
    t.pc=0x1028eb4#64 ∧ t.regs.read 3=(s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64 ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧ (∀ r : BitVec 5, r≠3 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg32 (.gpr 3) (s.mem.read32 (s.regs.read 22+12#64))).advancePC
  have E : execWords [0xb9400ec3] s=a := by
    change (if !(s.mem.canRead (s.regs.read 22+12#64) 4) then s.setStatus (.Exception "permission fault") else
      (s.writeReg .W32 (.gpr 3) ((s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64)).advancePC)=_
    simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false]
    unfold a State.writeReg State.writeReg32
    simp
  have B : execWords [0x1400005c] a=a.setPC (a.pc+368#64) := rfl
  dsimp only
  rw [show callerReturnWords=[0xb9400ec3,0x1400005c] by decide,exec_cons,E,B]
  refine ⟨?_,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+368#64=_
    rw [pc]; decide
  · intro r hr
    change (if r=3 then _ else s.regs.read r)=_
    rw [ite_eq_right hr]

private theorem fallback_setup_cmp (s : Arm64.State) :
    execWords [0x7100047f] s=(s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC := by
  change execAddSubImm .W32 .SUBS .xzr (.gpr 3) 1 false s=_
  have H : (s.readReg .W32 (.gpr 3)).truncate 32=(s.regs.read 3).truncate 32 := by
    change (((s.regs.read 3).truncate 32).zeroExtend 64).truncate 32=_
    simp
  unfold execAddSubImm evalAddSub
  dsimp only
  rw [H]
  rfl

/-- Positive width reaches the measured fallback setup body. -/
theorem caller_fallback_positive (s : Arm64.State) (pc : s.pc=0x1028eb4#64)
    (hw : ((s.regs.read 3).truncate 32).slt 1#32=false) :
    let t := execWords (callerFallbackSetupWords.take 2) s
    t.pc=0x1028ebc#64 ∧ t.regs=s.regs ∧ t.mem=s.mem ∧ t.sp=s.sp ∧ t.vregs=s.vregs := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  have E : execWords [0x54ffe56b] a=a.advancePC := by
    change (if ConditionHolds .LT (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2
      then _ else _)=_
    rw [cmp_one_lt,hw]
    rfl
  dsimp only
  rw [show callerFallbackSetupWords.take 2=[0x7100047f,0x54ffe56b] by decide,
    exec_cons,fallback_setup_cmp,E]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  change s.pc+4#64+4#64=_
  rw [pc]; decide

theorem fallback_guard_status (s : State)
    (hw : ((s.regs.read 3).truncate 32).slt 1#32=false) :
    (execWords (callerFallbackSetupWords.take 2) s).status=s.status := by
  let a := (s.setPState (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2).advancePC
  have E : execWords [0x54ffe56b] a=a.advancePC := by
    change (if ConditionHolds .LT (AddWithCarry32 ((s.regs.read 3).truncate 32) (~~~1#32) true).2
      then _ else _)=_
    rw [cmp_one_lt,hw]; rfl
  rw [show callerFallbackSetupWords.take 2=[0x7100047f,0x54ffe56b] by decide,exec_cons,fallback_setup_cmp,E]
  rfl

private theorem fallback_setup_min_load (s : Arm64.State)
    (hr : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true) :
    execWords [0xfc5c83a0] s=(s.writeVReg64 0 (s.mem.read64 (s.regs.read 29+(-56#64)))).advancePC := by
  change (if !(s.mem.canRead (s.regs.read 29+(-56#64)) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg64 0 (s.mem.read64 (s.regs.read 29+(-56#64)))).advancePC)=_
  simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem fallback_setup_y_load (s : Arm64.State)
    (ha : s.spAligned=true) (hr : s.mem.canRead (s.sp+128#64) 16=true) :
    execWords [0x3dc023e1] s=(s.writeVReg128 1 (s.mem.read128 (s.sp+128#64))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+128#64) 16) then s.setStatus (.Exception "permission fault") else
    (s.writeVReg128 1 (s.mem.read128 (s.sp+128#64))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

/-- Actual minimum and widened Y-coordinate loads before the fallback loop. -/
theorem caller_fallback_fp_setup (s : Arm64.State) (ha : s.spAligned=true)
    (hmin : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true)
    (hy : s.mem.canRead (s.sp+128#64) 16=true) :
    let t := execWords ((callerFallbackSetupWords.drop 2).take 3) s
    t.readVReg64 0=s.mem.read64 (s.regs.read 29+(-56#64)) ∧
    t.readVReg64 1=evalFpCvt32To64 ((s.mem.read128 (s.sp+128#64)).truncate 32) ∧
    t.mem=s.mem ∧ t.regs=s.regs ∧ t.sp=s.sp ∧ t.pc=s.pc+12#64 ∧
    (∀ r : BitVec 5, r≠0 → r≠1 → t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeVReg64 0 (s.mem.read64 (s.regs.read 29+(-56#64)))).advancePC
  let b := (a.writeVReg128 1 (s.mem.read128 (s.sp+128#64))).advancePC
  have A : execWords [0xfc5c83a0] s=a := fallback_setup_min_load s hmin
  have B : execWords [0x3dc023e1] a=b := fallback_setup_y_load a ha hy
  have C : execWords [0x1e22c021] b=
      ((b.writeVReg64 1 (evalFpCvt32To64 (b.readVReg32 1))).orFpsr
        (evalFpCvt32To64Flags (b.readVReg32 1))).advancePC := rfl
  dsimp only
  rw [show (callerFallbackSetupWords.drop 2).take 3=[0xfc5c83a0,0x3dc023e1,0x1e22c021] by decide,
    exec_cons,A,exec_cons,B,C]
  simp (config := {decide := true}) only [a,b,State.writeVReg64,State.writeVReg128,State.readVReg64,
    State.readVReg32,State.readVReg128,State.orFpsr,State.advancePC,VRegFile.write,VRegFile.read,
    BitVec.add_assoc,ite_true,ite_false]
  simp
  intro r h0 h1
  simp only [h0,h1,ite_false]

private theorem fallback_count_move (s : Arm64.State) :
    execWords [0x2a0303e8] s=(s.writeReg32 (.gpr 8) ((s.regs.read 3).truncate 32)).advancePC := by
  change (s.writeReg .W32 (.gpr 8) ((0#64 ||| shiftVal .W32
    (((s.regs.read 3).truncate 32).zeroExtend 64) .LSL 0).truncate 32 |>.zeroExtend 64)).advancePC=_
  simp [shiftVal,shift32,State.writeReg,State.writeReg32]

private theorem fallback_output_load (s : Arm64.State) (ha : s.spAligned=true)
    (hr : s.mem.canRead (s.sp+88#64) 8=true) :
    execWords [0xf9402fe9] s=(s.writeReg64 (.gpr 9) (s.mem.read64 (s.sp+88#64))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+88#64) 8) then s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 9) (s.mem.read64 (s.sp+88#64))).advancePC)=_
  simp only [ha,hr,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem fallback_output_offset (s : Arm64.State) :
    execWords [0x91002129] s=(s.writeReg64 (.gpr 9) (s.regs.read 9+8#64)).advancePC := by
  change (s.writeReg64 (.gpr 9) (AddWithCarry64 (s.regs.read 9) 8 false).1).advancePC=_
  have E (a : BitVec 64) : (AddWithCarry64 a 8 false).1=a+8#64 := by
    change ((0#65+((8#64).zeroExtend 65+a.zeroExtend 65)).truncate 64)=_
    bv_decide
  rw [E]

private theorem fallback_source_pair (s : Arm64.State) (ha : s.spAligned=true)
    (h0 : s.mem.canRead (s.sp+112#64) 8=true)
    (h1 : s.mem.canRead (s.sp+120#64) 8=true) :
    execWords [0xa9472beb] s=
      ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
        (.gpr 10) (s.mem.read64 (s.sp+120#64))).advancePC := by
  change (if !s.spAligned then s.setStatus (.Exception "SP alignment fault") else
    if !(s.mem.canRead (s.sp+112#64) 8 && s.mem.canRead (s.sp+112#64+8#64) 8) then
      s.setStatus (.Exception "permission fault") else
    ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
      (.gpr 10) (s.mem.read64 (s.sp+112#64+8#64))).advancePC)=_
  rw [BitVec.add_assoc,show 112#64+8#64=120#64 by decide]
  simp only [ha,h0,h1,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]

private theorem fallback_source_madd (s : Arm64.State) :
    execWords [0x9b1c296a] s=(s.writeReg64 (.gpr 10) (s.regs.read 10+s.regs.read 11*s.regs.read 28)).advancePC := rfl

private theorem fallback_coords_move (s : Arm64.State) :
    execWords [0xaa1303eb] s=(s.writeReg64 (.gpr 11) (s.regs.read 19)).advancePC := by
  change (s.writeReg64 (.gpr 11) (0#64 ||| shiftVal .W64 (s.regs.read 19) .LSL 0)).advancePC=_
  simp [shiftVal,shift64]

/-- Actual fallback count and three pointers, from PC 0x1028ec8. -/
theorem caller_fallback_pointer_setup (s : Arm64.State) (pc : s.pc=0x1028ec8#64)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+88#64) 8=true)
    (h1 : s.mem.canRead (s.sp+112#64) 8=true) (h2 : s.mem.canRead (s.sp+120#64) 8=true) :
    let t := execWords (callerFallbackSetupWords.drop 5) s
    t.pc=0x1028f40#64 ∧ t.regs.read 8=((s.regs.read 3).truncate 32).zeroExtend 64 ∧
    t.regs.read 9=s.mem.read64 (s.sp+88#64)+8#64 ∧
    t.regs.read 10=s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28 ∧
    t.regs.read 11=s.regs.read 19 ∧ t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠8 → r≠9 → r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, t.readVReg64 r=s.readVReg64 r) := by
  let a := (s.writeReg32 (.gpr 8) ((s.regs.read 3).truncate 32)).advancePC
  let b := (a.writeReg64 (.gpr 9) (s.mem.read64 (s.sp+88#64))).advancePC
  let c := (b.writeReg64 (.gpr 9) (s.mem.read64 (s.sp+88#64)+8#64)).advancePC
  let d := ((c.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
    (.gpr 10) (s.mem.read64 (s.sp+120#64))).advancePC
  let e := (d.writeReg64 (.gpr 10) (s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28)).advancePC
  let f := (e.writeReg64 (.gpr 11) (s.regs.read 19)).advancePC
  have A : execWords [0x2a0303e8] s=a := fallback_count_move s
  have B : execWords [0xf9402fe9] a=b := fallback_output_load a ha h0
  have C : execWords [0x91002129] b=c := fallback_output_offset b
  have D : execWords [0xa9472beb] c=d := fallback_source_pair c ha h1 h2
  have E : execWords [0x9b1c296a] d=e := fallback_source_madd d
  have F : execWords [0xaa1303eb] e=f := fallback_coords_move e
  have G : execWords [0x14000018] f=f.setPC (f.pc+96#64) := rfl
  dsimp only
  rw [show callerFallbackSetupWords.drop 5=[0x2a0303e8,0xf9402fe9,0x91002129,
    0xa9472beb,0x9b1c296a,0xaa1303eb,0x14000018] by decide,
    exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D,exec_cons,E,exec_cons,F,G]
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl⟩
  · change s.pc+4#64+4#64+4#64+4#64+4#64+4#64+96#64=_
    rw [pc]; decide
  · intro r h8 h9 h10 h11
    change (if r=11 then _ else if r=10 then _ else if r=10 then _ else if r=11 then _ else
       if r=9 then _ else if r=9 then _ else if r=8 then _ else s.regs.read r)=_
    rw [ite_eq_right h11,ite_eq_right h10,ite_eq_right h10,ite_eq_right h11,
      ite_eq_right h9,ite_eq_right h9,ite_eq_right h8]

theorem caller_return_prefix_frame (s : State)
    (hr : s.mem.canRead (s.regs.read 22+12#64) 4=true) (j : Fin 2) :
    let t := execWords (callerReturnWords.take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  have J : j.val=0 ∨ j.val=1 := by omega
  rcases J with J|J
  · rw [J]; exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [J]
    have E : execWords [0xb9400ec3] s=(s.writeReg32 (.gpr 3) (s.mem.read32 (s.regs.read 22+12#64))).advancePC := by
      change (if !(s.mem.canRead (s.regs.read 22+12#64) 4) then s.setStatus (.Exception "permission fault") else
        (s.writeReg .W32 (.gpr 3) ((s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64)).advancePC)=_
      simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false]
      simp [State.writeReg,State.writeReg32]
    rw [show callerReturnWords.take 1=[0xb9400ec3] by decide,E]
    exact ⟨rfl,rfl,rfl⟩

theorem fallback_fp_prefix_frame (s : State) (ha : s.spAligned=true)
    (hmin : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true)
    (hy : s.mem.canRead (s.sp+128#64) 16=true) (j : Fin 4) :
    let t := execWords (((callerFallbackSetupWords.drop 2).take 3).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := (s.writeVReg64 0 (s.mem.read64 (s.regs.read 29+(-56#64)))).advancePC
  have A : execWords [0xfc5c83a0] s=a := fallback_setup_min_load s hmin
  have B := fallback_setup_y_load a ha hy
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases J with J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show ((callerFallbackSetupWords.drop 2).take 3).take 1=[0xfc5c83a0] by decide,A]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show ((callerFallbackSetupWords.drop 2).take 3).take 2=[0xfc5c83a0,0x3dc023e1] by decide,exec_cons,A,B]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show ((callerFallbackSetupWords.drop 2).take 3).take 3=[0xfc5c83a0,0x3dc023e1,0x1e22c021] by decide,exec_cons,A,exec_cons,B]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩

theorem fallback_pointer_prefix_frame (s : State)
    (ha : s.spAligned=true) (h0 : s.mem.canRead (s.sp+88#64) 8=true)
    (h1 : s.mem.canRead (s.sp+112#64) 8=true) (h2 : s.mem.canRead (s.sp+120#64) 8=true)
    (j : Fin 7) :
    let t := execWords ((callerFallbackSetupWords.drop 5).take j.val) s
    t.mem=s.mem ∧ t.status=s.status ∧ t.pc=s.pc+BitVec.ofNat 64 (4*j.val) := by
  let a := (s.writeReg32 (.gpr 8) ((s.regs.read 3).truncate 32)).advancePC
  let b := (a.writeReg64 (.gpr 9) (s.mem.read64 (s.sp+88#64))).advancePC
  let c := (b.writeReg64 (.gpr 9) (s.mem.read64 (s.sp+88#64)+8#64)).advancePC
  let d := ((c.writeReg64 (.gpr 11) (s.mem.read64 (s.sp+112#64))).writeReg64
    (.gpr 10) (s.mem.read64 (s.sp+120#64))).advancePC
  have A : execWords [0x2a0303e8] s=a := fallback_count_move s
  have B : execWords [0xf9402fe9] a=b := fallback_output_load a ha h0
  have C : execWords [0x91002129] b=c := fallback_output_offset b
  have D : execWords [0xa9472beb] c=d := fallback_source_pair c ha h1 h2
  have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 := by omega
  rcases J with J|J|J|J|J|J|J
  all_goals dsimp only; rw [J]
  · exact ⟨rfl,rfl,by change s.pc=s.pc+0#64; bv_omega⟩
  · rw [show (callerFallbackSetupWords.drop 5).take 1=[0x2a0303e8] by decide,A]
    exact ⟨rfl,rfl,by change s.pc+4#64=_; bv_omega⟩
  · rw [show (callerFallbackSetupWords.drop 5).take 2=[0x2a0303e8,0xf9402fe9] by decide,exec_cons,A,B]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64=_; bv_omega⟩
  · rw [show (callerFallbackSetupWords.drop 5).take 3=[0x2a0303e8,0xf9402fe9,0x91002129] by decide,exec_cons,A,exec_cons,B,C]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64=_; bv_omega⟩
  · rw [show (callerFallbackSetupWords.drop 5).take 4=[0x2a0303e8,0xf9402fe9,0x91002129,0xa9472beb] by decide,exec_cons,A,exec_cons,B,exec_cons,C,D]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64=_; bv_omega⟩
  · rw [show (callerFallbackSetupWords.drop 5).take 5=[0x2a0303e8,0xf9402fe9,0x91002129,0xa9472beb,0x9b1c296a] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64+4#64=_; bv_omega⟩
  · rw [show (callerFallbackSetupWords.drop 5).take 6=[0x2a0303e8,0xf9402fe9,0x91002129,0xa9472beb,0x9b1c296a,0xaa1303eb] by decide,exec_cons,A,exec_cons,B,exec_cons,C,exec_cons,D]
    exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64+4#64+4#64+4#64=_; bv_omega⟩

/-- Readability contract at the actual FP64 return PC. -/
structure CallerFallbackSetupMemory (s : Arm64.State) : Prop where
  aligned : s.spAligned=true
  widthRead : s.mem.canRead (s.regs.read 22+12#64) 4=true
  minRead : s.mem.canRead (s.regs.read 29+(-56#64)) 8=true
  yRead : s.mem.canRead (s.sp+128#64) 16=true
  outRead : s.mem.canRead (s.sp+88#64) 8=true
  sourceStepRead : s.mem.canRead (s.sp+112#64) 8=true
  sourceBaseRead : s.mem.canRead (s.sp+120#64) 8=true

/-- Actual post-return fallback setup, stopping at the measured loop head. -/
def callerFallbackEntry (s : Arm64.State) : Arm64.State :=
  execWords (callerReturnWords ++ callerFallbackSetupWords) s

theorem caller_fallback_entry_effect (s : Arm64.State) (pc : s.pc=0x1028d40#64)
    (hw : (s.mem.read32 (s.regs.read 22+12#64)).slt 1#32=false)
    (M : CallerFallbackSetupMemory s) :
    let t := callerFallbackEntry s
    t.pc=0x1028f40#64 ∧ t.regs.read 8=(s.mem.read32 (s.regs.read 22+12#64)).zeroExtend 64 ∧
    t.regs.read 9=s.mem.read64 (s.sp+88#64)+8#64 ∧
    t.regs.read 10=s.mem.read64 (s.sp+120#64)+s.mem.read64 (s.sp+112#64)*s.regs.read 28 ∧
    t.regs.read 11=s.regs.read 19 ∧
    t.readVReg64 0=s.mem.read64 (s.regs.read 29+(-56#64)) ∧
    t.readVReg64 1=evalFpCvt32To64 ((s.mem.read128 (s.sp+128#64)).truncate 32) ∧
    t.mem=s.mem ∧ t.sp=s.sp ∧
    (∀ r : BitVec 5, r≠3 → r≠8 → r≠9 → r≠10 → r≠11 → t.regs.read r=s.regs.read r) ∧
    (∀ r : BitVec 5, r≠0 → r≠1 → t.readVReg64 r=s.readVReg64 r) := by
  let a := execWords callerReturnWords s
  let b := execWords (callerFallbackSetupWords.take 2) a
  let c := execWords ((callerFallbackSetupWords.drop 2).take 3) b
  have A := caller_return_width s pc M.widthRead
  obtain ⟨apc,aw,am,asp,ar,av⟩ := A
  have B := caller_fallback_positive a apc (by rw [aw]; simpa using hw)
  obtain ⟨bpc,br,bm,bsp,bv⟩ := B
  have ba : b.spAligned=true := by unfold State.spAligned; rw [bsp,asp]; exact M.aligned
  have C := caller_fallback_fp_setup b ba
    (by rw [bm,am,br,ar 29 (by decide)]; exact M.minRead)
    (by rw [bm,am,bsp,asp]; exact M.yRead)
  obtain ⟨cmn,cy,cm,cr,csp,cpc,cv⟩ := C
  have ca : c.spAligned=true := by unfold State.spAligned; rw [csp,bsp,asp]; exact M.aligned
  have D := caller_fallback_pointer_setup c (by rw [cpc,bpc]; decide) ca
    (by rw [cm,bm,am,csp,bsp,asp]; exact M.outRead)
    (by rw [cm,bm,am,csp,bsp,asp]; exact M.sourceStepRead)
    (by rw [cm,bm,am,csp,bsp,asp]; exact M.sourceBaseRead)
  obtain ⟨dpc,d8,d9,d10,d11,dm,dsp,dr,dv⟩ := D
  have E : callerFallbackEntry s=execWords (callerFallbackSetupWords.drop 5) c := by
    unfold callerFallbackEntry
    calc
      _ = execWords callerFallbackSetupWords a := by rw [exec_append]
      _ = execWords (callerFallbackSetupWords.take 2 ++
          ((callerFallbackSetupWords.drop 2).take 3 ++ callerFallbackSetupWords.drop 5)) a := by
        congr 1
      _ = _ := by rw [exec_append,exec_append]
  have mem : (execWords (callerFallbackSetupWords.drop 5) c).mem=s.mem :=
    dm.trans (cm.trans (bm.trans am))
  have sp : (execWords (callerFallbackSetupWords.drop 5) c).sp=s.sp :=
    dsp.trans (csp.trans (bsp.trans asp))
  dsimp only
  rw [E]
  refine ⟨dpc,?_,?_,?_,?_,?_,?_,mem,sp,?_,?_⟩
  · rw [d8,cr,br,aw]; simp
  · rw [d9,cm,bm,am,csp,bsp,asp]
  · rw [d10,cm,bm,am,csp,bsp,asp,cr,br,ar 28 (by decide)]
  · rw [d11,cr,br,ar 19 (by decide)]
  · rw [dv 0,cmn,bm,am,br,ar 29 (by decide)]
  · rw [dv 1,cy,bm,am,bsp,asp]
  · intro r h3 h8 h9 h10 h11
    rw [dr r h8 h9 h10 h11,cr,br,ar r h3]
  · intro r h0 h1
    rw [dv r,cv r h0 h1]
    exact (congrArg (fun v : VRegFile => (v.read r).truncate 64) bv).trans (av r)

end StereoApprox.Canonical
