import NoCompiler.ISA.Thumb.Model.Adequacy

/-!
Opt-in, single-instruction semantics for two Thumb encodings outside the
ordinary decoder. A caller selects the operands and must match both fetched
halfwords. The rules only cover execution outside IT blocks. They do not
extend the ordinary checker or give a step for other unsupported encodings.
-/
namespace NoCompiler.ISA.Thumb.Raw

/-- TBB [PC, Rm], T1, with a low or high general register index. -/
def tableByte (s : State) (rm : Reg4) : Addr32 := s.pc + 4 + s.reg rm

def tbbNext (s : State) (rm : Reg4) : State :=
  s.setPc (s.pc + 4 + 2 * read8 s.mem (tableByte s rm))

def Tbb (c : Code) (P : Perm32) (rm : Reg4) (s t : State) : Prop :=
  rm.val < 13 ∧ c.fetchRaw s.pc = some (.wide 0xe8df (0xf000 + BitVec.ofNat 16 rm.val)) ∧
  s.halted = false ∧ s.itState = 0 ∧ P.canRead (tableByte s rm) 1 ∧ t = tbbNext s rm

/-- STRD Rt, Rt2, [SP, #-imm8*4]!, T1. Both source operands are read
before writeback. The doubleword access requires word alignment. -/
def stackBase (s : State) (imm8 : BitVec 8) :=
  s.reg Reg4.sp - 4 * imm8.zeroExtend 32

def strdNext (s : State) (rt rt2 : Reg4) (imm8 : BitVec 8) : State :=
  let a := stackBase s imm8
  let m := storeRegs s.mem a s [rt,rt2]
  ((s.setMem m).setReg Reg4.sp a).setPc (s.pc + 4)

def strdHalf (rt rt2 : Reg4) (imm8 : BitVec 8) : BitVec 16 :=
  BitVec.ofNat 16 (rt.val * 4096 + rt2.val * 256 + imm8.toNat)

def StrdPre (c : Code) (P : Perm32) (rt rt2 : Reg4) (imm8 : BitVec 8) (s t : State) : Prop :=
  rt.val ≠ 13 ∧ rt.val ≠ 15 ∧ rt2.val ≠ 13 ∧ rt2.val ≠ 15 ∧
  c.fetchRaw s.pc = some (.wide 0xe96d (strdHalf rt rt2 imm8)) ∧
  s.halted = false ∧ s.itState = 0 ∧ aligned32 (stackBase s imm8) 4 ∧
  P.canWrite (stackBase s imm8) 8 ∧ t = strdNext s rt rt2 imm8

variable {s t : State} {c : Code} {P : Perm32} {r r' : Reg4} {imm : BitVec 8}

theorem Tbb.memory (h : Tbb c P r s t) : t.mem = s.mem := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  rfl

theorem StrdPre.frame (h : StrdPre c P r r' imm s t) : Frame P s.mem t.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,write,rfl⟩ := h
  exact storeRegs_frame [r,r'] _ _ _ write

/-- The explicit doubleword operation agrees with the existing evaluator
on the corresponding instruction syntax. -/
theorem StrdPre.exec (h : StrdPre c P r r' imm s t) :
    Thumb.exec .base (.strd r r' Reg4.sp (.pre (-(4 * (imm.toNat : Int))))) s = some t := by
  obtain ⟨_,a,_,b,_,_,clear,align,_,rfl⟩ := h
  have nr : r ≠ Reg4.pc := fun eq => a (by rw [eq])
  have nr' : r' ≠ Reg4.pc := fun eq => b (by rw [eq])
  have base : s.reg Reg4.sp + BitVec.ofInt 32 (-(4 * (imm.toNat : Int))) = stackBase s imm := by
    simp [stackBase,BitVec.ofInt_neg,BitVec.ofInt_mul,BitVec.sub_eq_add_neg]
  simp [Thumb.exec,Profile.allowsFeature,Instr.feature,itIllegal,State.inITBlock,
    clear,spWriteGuard,evalDualMode,base,align,State.advanceIT,strdNext,storeRegs,
    State.setPc,State.setReg,State.setMem,Reg4.sp,Reg4.pc,Instr.width] at *
  exact ⟨nr,nr'⟩

end NoCompiler.ISA.Thumb.Raw
