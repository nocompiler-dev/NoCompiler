import NoCompiler.ISA.Armv7EM.Model.FrameInvariant

namespace NoCompiler.ISA.Armv7EM

variable {prof : Profile} {c : Code} {P Q : Perm32} {s t : State} {i : Instr}
    {m m' m'' : Addr32 → Byte}

theorem Step.exec_of_instr (st : Step prof c P s t) (op : c.instr s.pc = some i) :
    Armv7EM.exec prof i s = some t := by
  cases st with
  | exec _ hi _ he =>
    cases Option.some.inj (op.symm.trans hi)
    exact he

theorem Frame.trans (first : Frame P m m') (second : Frame P m' m'') : Frame P m m'' :=
  fun x hx => (second x hx).trans (first x hx)

theorem Frame.weaken (fr : Frame P m m') (incl : ∀ x, P.writable x → Q.writable x) :
    Frame Q m m' := fun x hx => fr x fun hit => hx (incl x hit)

/-- A buffer starting at an argument, with modular byte offsets. -/
def bufferFrame (dst size : Word32) : Perm32 := ⟨[],[⟨dst,size.toNat⟩]⟩
/-- The first n bytes of a modular buffer have a common value. -/
def Filled (m : Addr32 → Byte) (dst n : Word32) (byte : Byte) :=
  ∀ x : Addr32, x - dst < n → m x = byte

theorem Filled.store {dst cursor : Word32} {v : Nat}
    (h : Filled m dst (cursor - dst) (BitVec.ofNat 8 v)) :
    Filled (writeLE m cursor v 1) dst (cursor + 1 - dst) (BitVec.ofNat 8 v) := by
  intro x hit
  simp only [writeLE]
  split
  · rfl
  · apply h
    bv_omega

theorem Filled.word_zero {dst n a : Word32} (h : Filled m dst n 0)
    (ok : ∀ j : Fin 4, a + BitVec.ofNat 32 j.val - dst < n) : read32 m a = 0 := by
  have eq : readLE m a 4 = readLE (fun _ => 0) a 4 :=
    readLE_congr fun j hj => h _ (ok ⟨j,hj⟩)
  exact (congrArg (BitVec.ofNat 32) eq).trans (by simp [readLE])


theorem Frame.buffer {dst size : Word32} (fr : Frame (bufferFrame dst size) m m')
    (incl : ∀ x : Addr32, (x - dst).toNat < size.toNat → Q.writable x) : Frame Q m m' := by
  apply fr.weaken
  rintro x ⟨r,hr,hit⟩
  obtain rfl := List.mem_singleton.mp hr
  exact incl x hit

/-- Propagate a postcondition to the exit itself. The step may represent
a whole nested call, provided it establishes the invariant and frame. -/
theorem run_post_frame {move : State → State → Prop} {inside inv : State → Prop}
    (run : Core.Run move inside s t) (start : inv s)
    (advance : ∀ {u v}, inside u → inv u → move u v → inv v ∧ Frame Q u.mem v.mem) :
    inv t ∧ Frame Q s.mem t.mem := by
  induction run with
  | done => exact ⟨start,fun _ _ => rfl⟩
  | step h st _ ih =>
    obtain ⟨next,fr⟩ := advance h start st
    obtain ⟨post,rest⟩ := ih next
    exact ⟨post,fr.trans rest⟩

/-- A successful register call in Thumb state requires an odd target.
The callee starts with the caller's memory and every register except LR. -/
theorem Step.blx {r : Reg4} (st : Step .base c P s t)
    (op : c.instr s.pc = some (.blx r)) (clear : s.itState = 0) :
    (s.reg r).getLsbD 0 = true ∧ t.pc = returnPc (s.reg r) ∧
    t.regs 14 = ((s.pc + 2) ||| 1) ∧ t.itState = 0 ∧ t.mem = s.mem ∧
    ∀ k, k ≠ 14 → t.regs k = s.regs k := by
  have he := st.exec_of_instr op
  simp [Armv7EM.exec,Profile.allowsFeature,Instr.feature,itIllegal,State.inITBlock,clear,spWriteGuard] at he
  obtain ⟨odd,rfl⟩ := he
  simp [State.advanceIT,State.setPc,State.setReg,State.inITBlock,clear,returnPc,Reg4.lr,Reg4.pc,odd]
  intro k hk
  simp [hk]

theorem Step.bx_lr (st : Step .base c P s t) (op : c.instr s.pc = some (.bx 14))
    (clear : s.itState = 0) :
    t.pc = returnPc (s.reg 14) ∧ t.itState = 0 ∧ t.halted = false ∧
    t.regs = s.regs ∧ t.mem = s.mem := by
  have he := st.exec_of_instr op
  have live : s.halted = false := by cases st; assumption
  simp [Armv7EM.exec,Profile.allowsFeature,Instr.feature,itIllegal,State.inITBlock,clear,
    spWriteGuard,bxWritePC] at he
  obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := he
  simp [State.advanceIT,State.setPc,State.inITBlock,clear,returnPc,live]

end NoCompiler.ISA.Armv7EM
