import Tests.ISA.Armv7EM.OEMiRoT

/-! The two straight-line blocks that prepare the arguments to boot_jump_to_RSS. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

private theorem literal {s : State} {Q : State → Prop} (pc : Addr32) (d : Reg4)
    (off : Int) (a : Addr32) (hd : d ≠ 15) (hs : d ≠ 13) (hp : pc ∈ suffixPCs ∧ pc ≠ 0x0c000408)
    (hi : image.instr pc = some (.ldrLit .w false d off 2))
    (he : alignDown4 (pc + 4#32) + BitVec.ofInt 32 off = a) (ha : aligned32 a 4)
    (next : Run Q (atPc (s.setReg d (read32 s.mem a)) (pc + 2))) :
    Run Q (atPc s pc) := by
  refine advance _ ⟨hp.1,.inl hp.2⟩ rfl hi ?_ ?_ next
  · simp [InstrOk, access, atPc, State.inITBlock, Profile.allowsFeature, Instr.feature,
      Perm32.top_canRead]
  · simp [exec, itIllegal, spWriteGuard, spWriteOk, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, atPc,
      show Reg4.pc = 15 from rfl, show Reg4.sp = 13 from rfl, MemWidth.bytes, loadMemVal,
      hd, hs, he, ha]

private theorem callJump {s : State} {Q : State → Prop} (pc : Addr32) (off : Int)
    (hp : pc ∈ suffixPCs ∧ pc ≠ 0x0c000408) (hi : image.instr pc = some (.bl off))
    (he : pc + 4#32 + BitVec.ofInt 32 off = 0x0c0003dc)
    (next : Run Q (atPc (s.setReg 14 ((pc + 4#32) ||| 1)) 0x0c0003dc)) :
    Run Q (atPc s pc) := by
  refine advance _ ⟨hp.1,.inl hp.2⟩ rfl hi ?_ ?_ next
  · unfold InstrOk access
    rw [noIT (s := atPc _ _) rfl]
    exact True.intro
  · simp [exec, itIllegal, spWriteGuard, Profile.allowsFeature, Instr.feature, State.advanceIT,
      State.inITBlock, State.setPc, State.setReg, atPc, Reg4.pc, Reg4.lr, he]

private theorem vectorLoad {s : State} {Q : State → Prop} (ha : aligned32 (s.regs 8) 4)
    (next : Run Q (atPc (s.setReg 2 (read32 s.mem (s.regs 8))) 0x0c00067c)) :
    Run Q (atPc s 0x0c000678) := by
  refine advance (.ldr .w false 2 8 (.off 0) 4)
    ⟨by change 0x0c000678 ∈ suffixPCs; decide, .inl (by change (0x0c000678 : Addr32) ≠ _; decide)⟩ rfl
    (by change image.instr 0x0c000678 = _; decide +kernel) ?_ ?_ next
  · simp [InstrOk, access, atPc, State.inITBlock, Profile.allowsFeature, Instr.feature,
      Perm32.top_canRead]
  · simp [exec, itIllegal, spWriteGuard, spWriteOk, Instr.width, Profile.allowsFeature,
      Instr.feature, State.advanceIT, State.inITBlock, State.setPc, State.setReg, State.reg,
      atPc, Reg4.pc, Reg4.sp, MemWidth.bytes, evalAddrMode, loadMemVal, ha]

structure Arguments where
  rss : Word32
  vector : Word32
  mpu : Word32
  sp : Word32

/-- Data obligations at the last basic block of each caller. In particular,
the word read through r8 on the quit path must be public across executions. -/
def Caller (p : Arguments) (s : State) : Prop :=
  Literals s.mem ∧ p.rss ≠ 0x0c0003dd ∧
  ((s = atPc s 0x0c000444 ∧ read32 s.mem 0x0c000474 = 0x0c0003dd ∧
    read32 s.mem 0x0c000470 = 0x0bf97000 ∧
    p = ⟨s.regs 6, 0x0bf97000, 0, s.regs 13⟩) ∨
   (s = atPc s 0x0c000674 ∧ read32 s.mem 0x0c0006bc = 0x0c0003dd ∧
    aligned32 (s.regs 8) 4 ∧
    p = ⟨s.regs 9, read32 s.mem (s.regs 8), 1, s.regs 13⟩))

def Prepared (p : Arguments) (t : State) : Prop :=
  Entry t ∧ t.regs 1 = p.rss ∧ t.regs 2 = p.vector ∧ t.regs 3 = p.mpu ∧ t.regs 13 = p.sp

theorem prepare (p : Arguments) (s : State) (h : Caller p s) : Run (Prepared p) s := by
  rcases h with ⟨hl, hn, (⟨hp, self, vec, rfl⟩ | ⟨hp, self, ha, rfl⟩)⟩
  · conv => rhs; rw [hp]
    refine movs 0x0c000444 3 0 (by decide) (by decide) (by decide +kernel) ?_
    refine mov 0x0c000446 1 6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
    refine literal 0x0c000448 2 36 0x0c000470 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by unfold aligned32; decide) ?_
    refine literal 0x0c00044a 0 40 0x0c000474 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by unfold aligned32; decide) ?_
    refine callJump 0x0c00044c (-116) (by decide) (by decide +kernel) (by decide) ?_
    exact .done ⟨⟨rfl, hl, self, hn⟩, rfl, vec, rfl, rfl⟩
  · conv => rhs; rw [hp]
    refine movs 0x0c000674 3 1 (by decide) (by decide) (by decide +kernel) ?_
    refine mov 0x0c000676 1 9 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ?_
    apply vectorLoad
    · exact ha
    refine literal 0x0c00067c 0 60 0x0c0006bc (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by unfold aligned32; decide) ?_
    refine callJump 0x0c00067e (-678) (by decide) (by decide +kernel) (by decide) ?_
    exact .done ⟨⟨rfl, hl, self, hn⟩, rfl, rfl, rfl, rfl⟩

def Result (p : Arguments) (t : State) : Prop :=
  ∃ u, Prepared p u ∧ Handoff u t

theorem caller_zeroization (p : Arguments) (s : State) (h : Caller p s) :
    Core.Exec (Step .base image Perm32.top) Inside (Result p) s := by
  refine Core.Reach.trans (prepare p s h) ?_
  intro u hu
  exact Core.Exec.mono (fun _ hv => ⟨u, hu, hv⟩) (zeroization u hu.1)

theorem caller_noninterference (p : Arguments) :
    Erasure.Noninterference (Step .base image Perm32.top) Inside
      (fun s t => Caller p s ∧ Caller p t) observed := by
  refine Erasure.of_post (caller_zeroization p) (fun _ _ h => h) ?_
  rintro _ _ u v _ ⟨s, ⟨hs,s1,s2,s3,sp⟩, hu⟩ ⟨t, ⟨ht,t1,t2,t3,tp⟩, hv⟩
  exact handoff_agree s t u v ⟨hs,ht,s1.trans t1.symm,s2.trans t2.symm,
    s3.trans t3.symm,sp.trans tp.symm⟩ hu hv

-- Both caller contracts are inhabited with the actual flash literals. The
-- two samples may differ at every byte of the wipe range and in r4.
private def exampleCaller (pc : Addr32) (b : Byte) : State :=
  { sample b with pc, regs := fun r =>
      if r = 6 ∨ r = 9 then 0x0bf90001
      else if r = 8 then 0x0c000470 else (sample b).regs r }

example (b : Byte) : Caller ⟨0x0bf90001,0x0bf97000,0,0⟩ (exampleCaller 0x0c000444 b) := by
  refine ⟨(sample_entry b).2.1, by decide, .inl ⟨rfl, ?_, ?_, rfl⟩⟩
  · change read32 (sample 0).mem 0x0c000474 = _
    decide +kernel
  · change read32 (sample 0).mem 0x0c000470 = _
    decide +kernel

example (b : Byte) : Caller ⟨0x0bf90001,0x0bf97000,1,0⟩ (exampleCaller 0x0c000674 b) := by
  refine ⟨(sample_entry b).2.1, by decide, .inr ⟨rfl, ?_, ?_, ?_⟩⟩
  · change read32 (sample 0).mem 0x0c0006bc = _
    decide +kernel
  · change aligned32 0x0c000470 4
    unfold aligned32
    decide
  · have h : read32 (sample b).mem 0x0c000470 = 0x0bf97000 := by
      change read32 (sample 0).mem 0x0c000470 = _
      decide +kernel
    exact congrArg (fun v => Arguments.mk 0x0bf90001 v 1 0) h.symm

#print axioms caller_zeroization
#print axioms caller_noninterference

end NoCompiler.ISA.Armv7EM.OEMiRoT
