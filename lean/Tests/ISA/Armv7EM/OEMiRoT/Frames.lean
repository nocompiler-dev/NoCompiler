import Tests.ISA.Armv7EM.OEMiRoT.Stack
import Tests.ISA.Armv7EM.OEMiRoT.Provenance

/-! Pair calls with returns by checking all incoming edges of each frame.
An outer frame stays live across the entire nested context_boot_go. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

def Layout.live (l : Layout) (pc : Nat) : Bool :=
  if l.entry == 0x0c00837c then
    (0x0c008380 ≤ pc && pc < 0x0c008412) || (0x0c007a68 ≤ pc && pc < 0x0c00836c)
  else l.entry.toNat < pc && pc ≤ l.exitPC.toNat

def Layout.edge (l : Layout) (src dst : Nat) : Bool :=
  (dst != l.entry.toNat || src == l.callPC.toNat) &&
    (!l.live dst || src == l.entry.toNat || l.live src)

def frameCheck (elf : Image) (pc : Nat) : Bool :=
  match flow elf pc with
  | .edges xs => xs.all fun dst => layouts.all fun l => l.edge pc dst
  | _ => true

abbrev Bases := Layout → Addr32

/-- Derive the memory frame from the instruction's access, including IT skips. -/
def writes : Access → List Region32
  | .wr a n => [⟨a,n⟩]
  | _ => []

def Avoids (c : Code) (s t : State) (slot : Addr32) : Mode → Prop
  | .single | .restore _ => ∀ i, c.instr s.pc = some i →
      ∀ r ∈ writes (access .base i s), ∀ j : Nat, j < 4 → ¬ r.mem (slot + BitVec.ofNat 32 j)
  | .helper | .platform _ => read32 t.mem slot = read32 s.mem slot

private theorem avoids_step {c : Code} {P : Perm32} {s t : State} {slot : Addr32}
    (step : Step .base c P s t) (h : Avoids c s t slot .single) :
    read32 t.mem slot = read32 s.mem slot := by
  cases step with
  | @exec i live hi ok he =>
    let Q : Perm32 := ⟨P.rd ++ P.wr, writes (access .base i s)⟩
    have perm : InstrOk .base Q i s := by
      unfold InstrOk at ok ⊢
      cases ha : access .base i s <;> rw [ha] at ok
      · exact ok
      · trivial
      · intro j hj
        obtain ⟨r,hr,hm⟩ := ok j hj
        exact ⟨r,List.mem_append.mpr (.inl hr),hm⟩
      · rename_i a n
        intro j hj
        refine ⟨⟨a,n⟩,by simp [Q,ha,writes],?_⟩
        simp only [Machine.Region.mem, show a + BitVec.ofNat 32 j - a = BitVec.ofNat 32 j by bv_omega, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
    have small : Step .base c Q s t := .exec live hi perm he
    refine congrArg (BitVec.ofNat 32) (readLE_congr fun j hj => small.frame _ ?_)
    rintro ⟨r,hr,hm⟩
    exact h i hi r hr j hj hm

theorem Avoids.word {c : Code} {P : Perm32} {s t : State} {slot : Addr32} {m : Mode}
    (h : Avoids c s t slot m) (run : Segment c P s t m) :
    read32 t.mem slot = read32 s.mem slot := by
  cases run with
  | single step _ | restore step _ _ _ => exact avoids_step step h
  | helper | platform => exact h

/-- The stack pointer is sampled after each PUSH and checked at POP.
Only the four bytes of each active link need write protection. -/
structure Discipline (c : Code) (s t : State) (b d : Bases) : Prop where
  enter : ∀ l ∈ layouts, s.pc = l.callPC → s.itState = 0
  base : ∀ l ∈ layouts, s.pc = l.entry → d l = t.reg Reg4.sp
  keep : ∀ l ∈ layouts, l.live s.pc.toNat → l.live t.pc.toNat →
    d l = b l ∧ Avoids c s t (b l + BitVec.ofNat 32 (4*l.saved.length)) (mode c s.pc)

inductive Dispatch (c : Code) (P : Perm32) (b : Bases) (s t : State) : Prop
  | ordinary (run : Segment c P s t (mode c s.pc))
      (other : ∀ lr, mode c s.pc ≠ .restore lr)
  | pop (l : Layout) (member : l ∈ layouts) (atExit : s.pc = l.exitPC)
      (sp : s.reg Reg4.sp = b l) (clear : s.itState = 0) (step : Step .base c P s t)

inductive Prefix (elf : Image) (P : Perm32) (p : PublicData) (start : State) :
    State → Bases → Prop
  | resetPC {b} (pc : start.pc.toNat = reset) : Prefix elf P p start start b
  | more {s t b d xs} (prev : Prefix elf P p start s b)
      (active : flow elf s.pc.toNat = .edges xs)
      (step : Dispatch (linked elf) P b s t)
      (stack : Discipline (linked elf) s t b d)
      (localData : Local p (mode (linked elf) s.pc) s t) : Prefix elf P p start t d

structure Origin (c : Code) (P : Perm32) (s : State) (b : Bases) : Prop where
  entered : ∀ l ∈ layouts, s.pc = l.entry →
    ∃ a : State, a.pc = l.callPC ∧ a.itState = 0 ∧ Step .base c P a s
  pushed : ∀ l ∈ layouts, l.live s.pc.toNat →
    ∃ a u v : State, a.pc = l.callPC ∧ a.itState = 0 ∧ Step .base c P a u ∧
      Step .base c P u v ∧ b l = v.reg Reg4.sp ∧ read32 s.mem (l.slot v) = read32 v.mem (l.slot v)

private theorem singleStep {c : Code} {P : Perm32} {s t : State}
    (run : Segment c P s t (mode c s.pc)) (h : mode c s.pc = .single) :
    Step .base c P s t := by
  rw [h] at run
  cases run with | single step _ => exact step

theorem Origin.advance {c : Code} {P : Perm32} {s t : State} {b d : Bases}
    (calls : layouts.all (·.check c) = true)
    (o : Origin c P s b) (run : Segment c P s t (mode c s.pc))
    (stack : Discipline c s t b d)
    (edges : ∀ l ∈ layouts, l.edge s.pc.toNat t.pc.toNat = true) :
    Origin c P t d := by
  have modes : ∀ l ∈ layouts, mode c l.callPC = .single ∧ mode c l.entry = .single := by
    intro l hl
    have h := List.all_eq_true.mp calls l hl
    simp only [Layout.check, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  simp only [Layout.edge, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, Bool.not_eq_true', BitVec.toNat_inj] at edges
  constructor
  · intro l hl pc
    have src := (edges l hl).1.resolve_left (fun ne => ne (congrArg BitVec.toNat pc))
    exact ⟨s,src,stack.enter l hl src,singleStep run (by rw [src]; exact (modes l hl).1)⟩
  · intro l hl live
    rcases (edges l hl).2 with (bad | src) | prior
    · simp [live] at bad
    · obtain ⟨a,pc,it,call⟩ := o.entered l hl src
      exact ⟨a,s,t,pc,it,call,singleStep run (by rw [src]; exact (modes l hl).2),
        stack.base l hl src,rfl⟩
    · obtain ⟨a,u,v,pc,it,call,push,base,word⟩ := o.pushed l hl prior
      obtain ⟨eq,protect⟩ := stack.keep l hl prior live
      refine ⟨a,u,v,pc,it,call,push,eq.trans base,Eq.trans ?_ word⟩
      rw [base] at protect
      exact protect.word run

theorem Prefix.sound {elf : Image} {P : Perm32} {p : PublicData} {start t : State}
    {b : Bases} {pcs : List Nat} (ok : certified elf pcs = true)
    (calls : layouts.all (·.check (linked elf)) = true)
    (edges : pcs.all (frameCheck elf) = true)
    (safe : ProtectsPool P) (init : LoadedPool elf start) (run : Prefix elf P p start t b) :
    History elf P p start t ∧ Origin (linked elf) P t b := by
  induction run with
  | resetPC pc =>
    refine ⟨.beginBoot pc, ?_, ?_⟩
    · intro l hl he
      have h : ∀ l ∈ layouts, reset ≠ l.entry.toNat := by decide
      exact False.elim (h l hl (pc.symm.trans (congrArg BitVec.toNat he)))
    · intro l hl
      rw [pc]
      have h : ∀ l ∈ layouts, l.live reset = false := by decide
      simp [h l hl]
  | @more s t b d xs _ active step stack localData ih =>
    obtain ⟨hist,o⟩ := ih
    have seg : Segment (linked elf) P s t (mode (linked elf) s.pc) := by
      cases step with
      | ordinary run _ => exact run
      | pop l hl pc sp clear pop =>
        have live : ∀ l ∈ layouts, l.live l.exitPC.toNat = true := by decide
        obtain ⟨a,u,v,ha,it,call,push,base,word⟩ := o.pushed l hl (pc.symm ▸ live l hl)
        exact Layout.restore (List.all_eq_true.mp calls l hl) ha it call push
          (sp.trans base) word pc clear pop
    have mem := (hist.trace.sound ok safe init).2.1
    simp only [certified, Bool.and_eq_true, List.all_eq_true] at ok
    have check := ok.2 _ mem
    simp only [checkPC, BitVec.ofNat_toNat, active, Bool.and_eq_true, beq_iff_eq] at check
    have edge := List.all_eq_true.mp edges _ mem
    simp only [frameCheck, active, List.all_eq_true] at edge
    exact ⟨.next hist active seg localData, o.advance calls seg stack (edge _ (seg.sound check.2))⟩

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
