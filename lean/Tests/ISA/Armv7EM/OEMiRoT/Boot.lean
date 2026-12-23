import Tests.ISA.Armv7EM.OEMiRoT.Frames

/-! Compose the finite reset prefix with the terminating erasure suffix.
Both phases use instructions in the same linked ELF. The prefix models
platform operations and helper calls under the stated contracts. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

def sameSuffix (c : Code) : Bool :=
  suffixPCs.all fun pc => c.fetchRaw pc == image.fetchRaw pc

def audit (elf : Image) (pcs : List Nat) : Bool :=
  checked elf pcs && (sameSuffix (linked elf) && layouts.all (·.check (linked elf)) && pcs.all (frameCheck elf (linked elf)))

theorem liftSuffix {c : Code} {s : State} {Q : State → Prop}
    (ok : sameSuffix c = true) (run : Run Q s) :
    Core.Reach (Step .base c Perm32.top) Inside Q s := by
  induction run with
  | done h => exact .done h
  | @step u hd existsStep _ ih =>
    have fetchEq := eq_of_beq (List.all_eq_true.mp ok u.pc hd.1)
    obtain ⟨v, hv⟩ := existsStep
    have step : Step .base c Perm32.top u v := by
      cases hv with
      | exec live hi hperm he =>
        refine .exec live ?_ hperm he
        simpa only [Code.instr, fetchEq] using hi
    exact .step hd ⟨v,step⟩ fun w hw => (Step.det step hw) ▸ ih v hv

/-- The public decision is loader versus application. The arguments are
computed from the earlier source reads, independently of the final registers. -/
def release (p : PublicData) (addr : Nat) : Arguments :=
  if addr = loader then ⟨p.rss,0x0bf97000,0,loaderSP p.z⟩ else ⟨p.rss,p.vector,1,initialSP - 352⟩

structure Boot (elf : Image) (P : Perm32) (p : PublicData) (start s : State) : Prop where
  safe : ProtectsPool P
  loaded : LoadedPool elf start
  history : Prefix elf P p start s
  stop : flow elf s.pc.toNat = .stop
  target : p.rss ≠ 0x0c0003dd

theorem Boot.caller {elf : Image} {P : Perm32} {p : PublicData} {start s : State}
    {pcs : List Nat} (ok : audit elf pcs = true) (boot : Boot elf P p start s) :
    Caller (release p s.pc.toNat) s := by
  simp only [audit, Bool.and_eq_true] at ok
  have checks := ok.1
  simp only [checked, Bool.and_eq_true] at checks
  obtain ⟨hist,it,running,routed,_⟩ := boot.history.sound checks.1 ok.2.1.2 ok.2.2 boot.safe boot.loaded
  have inv := hist.invariant ok.1 boot.safe boot.loaded
  have chk := ok.1
  simp only [checked, certified, Bool.and_eq_true] at chk
  have cert : certified elf pcs = true := by
    simpa only [certified, Bool.and_eq_true] using chk.1
  obtain ⟨path,_,flashAtStop⟩ := hist.trace.sound cert boot.safe boot.loaded
  have rd := flashAtStop.word chk.1.1.2
  have lit : Literals s.mem := ⟨rd _ _ (by decide), rd _ _ (by decide)⟩
  have clear : s.itState = 0 := by
    rw [it]
    rcases covered chk.1.1.1.2 path boot.stop with h|h <;> rw [h] <;> decide
  have live : s.halted = false := by
    apply running
    rcases covered chk.1.1.1.2 path boot.stop with h|h <;> rw [h] <;> decide
  refine atCaller chk.1.1.1.2 ⟨path, boot.stop, live, clear, lit, ?_, ?_, ?_⟩
  · unfold release; split <;> exact boot.target
  · intro pc
    have hr : s.regs 6 = p.rss := inv .loaderRSS (by rw [pc]; decide)
    have sp : s.regs 13 = loaderSP p.z := routed.2 _ (by rw [pc]; rfl)
    exact ⟨rd _ _ (by decide), rd _ _ (by decide), by simp [pc, release, hr, sp]⟩
  · intro pc
    have hr : s.regs 9 = p.rss := inv .quitRSS (by rw [pc]; decide)
    have sp : s.regs 13 = initialSP - 352 := routed.2 _ (by rw [pc]; rfl)
    have ptr : s.regs 8 = vectorSlot := inv .slotPtr (by rw [pc]; decide)
    have val : read32 s.mem vectorSlot = p.vector := inv .slot (by rw [pc]; decide)
    refine ⟨rd _ _ (by decide), ?_, ?_⟩
    · rw [ptr]; unfold aligned32; decide
    · rw [ptr, val]; simp [pc, release, quit, loader, hr, sp]

theorem boot_zeroization {elf : Image} {P : Perm32} {p : PublicData} {start s : State}
    {pcs : List Nat} (ok : audit elf pcs = true) (boot : Boot elf P p start s) :
    Core.Exec (Step .base (linked elf) Perm32.top) Inside (Result (release p s.pc.toNat)) s := by
  have matchCode := ok
  simp only [audit, Bool.and_eq_true] at matchCode
  exact liftSuffix matchCode.2.1.1 (caller_zeroization _ _ (boot.caller ok))

/-- Handoff observations agree for two finite prefixes with the same
released data. The starting states, scratch RAM and intermediate routes
may differ. Termination is guaranteed from the first cut point onwards. -/
theorem boot_noninterference {elf : Image} {P Q : Perm32} {p q : PublicData}
    {a b s t : State} {pcs : List Nat} (ok : audit elf pcs = true)
    (left : Boot elf P p a s) (right : Boot elf Q q b t)
    (same : release p s.pc.toNat = release q t.pc.toNat) :
    Core.Exec (Step .base (linked elf) Perm32.top) Inside (fun u =>
      Core.Exec (Step .base (linked elf) Perm32.top) Inside (observed.Agree u) t) s := by
  have rhs := boot_zeroization ok right
  rw [← same] at rhs
  refine Core.Exec.mono ?_ (boot_zeroization ok left)
  rintro u ⟨x, ⟨hx,x1,x2,x3,xsp⟩,hu⟩
  refine Core.Exec.mono ?_ rhs
  rintro v ⟨y, ⟨hy,y1,y2,y3,ysp⟩,hv⟩
  exact handoff_agree x y u v ⟨hx,hy,x1.trans y1.symm,x2.trans y2.symm,
    x3.trans y3.symm,xsp.trans ysp.symm⟩ hu hv

#print axioms boot_zeroization
#print axioms boot_noninterference
theorem Boot.loader_iff {elf : Image} {P : Perm32} {p : PublicData} {a s : State}
    {pcs : List Nat} (ok : audit elf pcs = true) (boot : Boot elf P p a s) :
    s.pc.toNat = loader ↔ toLoader p.z = true := by
  simp only [audit, checked, Bool.and_eq_true] at ok
  obtain ⟨hist,_,_,routed,_⟩ := boot.history.sound ok.1.1 ok.2.1.2 ok.2.2 boot.safe boot.loaded
  have path := (hist.trace.sound ok.1.1 boot.safe boot.loaded).1
  have valid := ok.1.1
  simp only [certified, Bool.and_eq_true] at valid
  have al := routed.1
  rcases covered valid.1.1.2 path boot.stop with h|h <;> rw [h] at al ⊢
  · change toLoader p.z = true at al
    simp [al]
  · change (!toLoader p.z) = true at al
    simp at al
    simp [al,quit,loader]

/-- Compare source observations only. The loader ignores the application vector. -/
theorem boot_noninterference_inputs {elf : Image} {P Q : Perm32} {p q : PublicData}
    {a b s t : State} {pcs : List Nat} (ok : audit elf pcs = true)
    (left : Boot elf P p a s) (right : Boot elf Q q b t)
    (signals : p.z = q.z) (rss : p.rss = q.rss)
    (operands : toLoader p.z = false → p.operands = q.operands) :
    Core.Exec (Step .base (linked elf) Perm32.top) Inside (fun u =>
      Core.Exec (Step .base (linked elf) Perm32.top) Inside (observed.Agree u) t) s := by
  apply boot_noninterference ok left right
  simp only [release,left.loader_iff ok,right.loader_iff ok,← signals,rss]
  cases h : toLoader p.z with
  | true => simp
  | false => simp [PublicData.vector,operands h]

#print axioms boot_noninterference_inputs

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
