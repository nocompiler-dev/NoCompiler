import ResultSteps
namespace London.Query
open NoCompiler NoCompiler.ISA.AArch64 Arm64 London.Pop
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {P : Plan} {s l r u v : State} {pc : W}

namespace Output

def Safe (P : Plan) :=
  ∀ s l r pc, Reach P s l r → Sync P s pc l r → Guard P s pc l r

theorem advance_pair (h : Sync P s pc l r) (g : Guard P s pc l r)
    (hl : StepL l u) (hr : StepR r v) (site : pc ∈ sites) : Next P s u v := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at site
  rcases site with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stepa84 h g hl hr
  · exact stepa88 h g hl hr
  · exact stepa8c h g hl hr
  · exact stepa90 h g hl hr
  · exact stepa94 h g hl hr
  · exact stepa98 h g hl hr
  · exact stepa9c h g hl hr
  · exact stepaa0 h g hl hr
  · exact stepaa4 h g hl hr
  · exact stepaa8 h g hl hr
  · exact stepaac h g hl hr
  · exact stepab0 h g hl hr
  · exact stepab4 h g hl hr
  · exact stepab8 h g hl hr
  · exact stepabc h g hl hr
  · exact stepac0 h g hl hr
  · exact stepac4 h g hl hr
  · exact stepac8 h g hl hr
  · exact stepacc h g hl hr
  · exact stepad0 h g hl hr
  · exact stepad4 h g hl hr
  · exact stepad8 h g hl hr
  · exact stepadc h g hl hr
  · exact stepae0 h g hl hr
  · exact stepae4 h g hl hr
  · exact stepae8 h g hl hr
  · exact stepaec h g hl hr
  · exact stepaf0 h g hl hr
  · exact stepaf4 h g hl hr
  · exact stepaf8 h g hl hr
  · exact stepafc h g hl hr
  · exact stepb00 h g hl hr
  · exact stepb04 h g hl hr
  · exact stepb08 h g hl hr
  · exact stepb0c h g hl hr
  · exact stepb10 h g hl hr
  · exact stepb14 h g hl hr
  · exact stepb18 h g hl hr
  · exact stepb1c h g hl hr
  · exact stepb20 h g hl hr
  · exact stepb24 h g hl hr
  · exact stepb28 h g hl hr
  · exact stepb2c h g hl hr
  · exact stepb30 h g hl hr
  · exact stepb34 h g hl hr
  · exact stepb38 h g hl hr
  · exact stepb3c h g hl hr
  · exact stepb40 h g hl hr
  · exact stepb44 h g hl hr

theorem finish (atPC : At 0x225b48 l r) (h : Sync P s 0x225b48 l r) :
    Post P s .result l r := by
  refine ⟨atPC,atPC.left.trans atPC.right.symm,atPC.liveL.trans atPC.liveR.symm,?_,
    fun x _ => h.memory.outer x⟩
  intro k hk
  simp only [obs,preservedRegs,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.regs 8 (by decide)
  · exact h.regs 15 (by decide)
  · exact h.regs 19 (by decide)
  · exact h.regs 20 (by decide)
  · exact h.regs 21 (by decide)
  · exact h.regs 22 (by decide)
  · exact h.regs 23 (by decide)
  · exact h.regs 24 (by decide)
  · exact h.regs 25 (by decide)
  · exact h.regs 26 (by decide)
  · exact h.regs 27 (by decide)
  · exact h.regs 28 (by decide)
  · exact h.regs 29 (by decide)
  · exact h.sp

theorem loop (safe : Safe P) (reach : Reach P s l r)
    (atPC : At pc l r) (h : Sync P s pc l r)
    (site : pc = 0x225b48 ∨ D.mem pc ∧ pc ∈ sites)
    (left : Rel.Run rust D l u) (right : Rel.Run packed D r v) :
    Post P s .result u v := by
  induction left generalizing pc r with
  | done out =>
    have endPC := site.resolve_right (fun e => out ⟨atPC.left ▸ e.1,atPC.liveL⟩)
    subst pc
    have stop := CSR.stop_run (fun hd => (by decide : ¬ D.mem 0x225b48)
      (atPC.right ▸ hd.1)) right
    rw [stop]
    exact finish atPC h
  | @step l a u hd st _ ih =>
    have here := site.resolve_left (fun e =>
      (by decide : ¬ D.mem 0x225b48) ((atPC.left.trans e) ▸ hd.1))
    cases right with
    | done out => exact False.elim (out ⟨atPC.right ▸ here.1,atPC.liveR⟩)
    | @step r b v hd' st' rest =>
      obtain ⟨q,site',atQ,hq⟩ := advance_pair h (safe s l r pc reach h) st st' here.2
      have reach' : Reach P s a b :=
        ⟨reach.1,reach.2.1,
          reach.2.2.1.trans (.step ⟨inside false .result _ hd.1,hd.2⟩ st (.refl _)),
          reach.2.2.2.trans (.step ⟨inside true .result _ hd'.1,hd'.2⟩ st' (.refl _))⟩
      exact ih reach' atQ hq site' rest

end Output

theorem result_ok (safe : Output.Safe P) : Obligation P .result := by
  intro s l r u v pre ent pl pr cut left right
  cases cut with
  | @result _ _ pc atPC start data =>
    have h : Output.Sync P s pc l r := by
      refine ⟨atPC.left,atPC.right,data.inv.1.1,?_,?_,data.inv.2.2,data.records⟩
      · intro k hk
        apply data.inv.1.2
        rcases start with rfl|rfl <;> simp [Output.live] at hk <;> exact hk
      · rcases start with rfl|rfl <;> exact fun f => ((by decide : ¬ Output.flags _ = true) f).elim
    exact Output.loop safe ⟨pre,ent,pl,pr⟩ atPC h
      (by rcases start with rfl|rfl <;> decide) left right

theorem phases (P : Plan) (init : ∀ s, Pre P s → Initial P s)
    (pop : PopsSafe P) (lookup : LookupSafe P) (rows : RowsSafe P)
    (stack : StackSafe P) (output : Output.Safe P) : ∀ phase, Obligation P phase := by
  intro phase
  cases phase with
  | init => exact init_ok init
  | pop => exact pop_ok pop
  | filter => exact filter_ok lookup
  | row => exact row_ok rows
  | header => exact header_ok stack
  | result => exact result_ok output

/-- One trace-disabled query, through the path and result stores.
    The caller must establish the layout and safety contracts on reachable states. -/
theorem final_equiv (P : Plan) (init : ∀ s, Pre P s → Initial P s)
    (pop : PopsSafe P) (lookup : LookupSafe P) (rows : RowsSafe P)
    (stack : StackSafe P) (output : Output.Safe P) :
    Rel.PartialEquivWithScratch rust (domain false) 0x225850 packed (domain true) 0x225850
      (Pre P) obs P.io P.work := by
  exact goal_of_obligations (phases P init pop lookup rows stack output)

/-- In particular, both finished runs reach the timer boundary.
    Every protected word, including all path and result words, agrees. -/
theorem completed (P : Plan) (init : ∀ s, Pre P s → Initial P s)
    (pop : PopsSafe P) (lookup : LookupSafe P) (rows : RowsSafe P)
    (stack : StackSafe P) (output : Output.Safe P)
    (pre : Pre P s) (entry : Rel.RelEntry (domain false) (domain true) s)
    (pc0 : s.pc = 0x225850)
    (left : Rel.Run rust (domain false) s u) (right : Rel.Run packed (domain true) s v) :
    At 0x225b48 u v ∧ (∀ a, CSR.PublicWord s P.io a → u.mem.read64 a = v.mem.read64 a) := by
  obtain ⟨_,run⟩ := Core.Run.toN left
  obtain ⟨atPC,eq⟩ := simulate (phases P init pop lookup rows stack output) pre entry
    (.refl _) (.refl _) (.init ⟨pc0,pc0,entry.live,entry.live⟩) run right
  refine ⟨atPC,?_⟩
  intro a pub
  apply CSR.word_eq
  intro i hi
  exact eq.protectedByte pre.2.2 (pub i hi)
    (by simp [Spec.stackRegion,obs,Machine.Region.mem])

#print axioms completed
#print axioms result_ok
#print axioms final_equiv
end London.Query
