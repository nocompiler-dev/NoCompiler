import NoCompiler.ISA.Armv7EM.Model.Machine

/-! Terminal observations for handoffs without an ABI return. The byte predicate can
include the entire old stack. No assumption is made about unobserved memory. -/
namespace NoCompiler.ISA.Armv7EM.Erasure

structure Observation where
  reg : Reg4 → Prop
  byte : Addr32 → Prop

def Observation.Agree (o : Observation) (s t : State) : Prop :=
  s.pc = t.pc ∧ (∀ r, o.reg r → s.reg r = t.reg r) ∧
    ∀ a, o.byte a → s.mem a = t.mem a

/-- Both executions must reach their first exit without getting stuck. -/
def Noninterference (step : State → State → Prop) (inside : State → Prop)
    (related : State → State → Prop) (o : Observation) : Prop :=
  ∀ s t, related s t →
    Core.Exec step inside (fun u => Core.Exec step inside (o.Agree u) t) s

theorem of_post {step : State → State → Prop} {inside entry : State → Prop}
    {post related : State → State → Prop} {o : Observation}
    (run : ∀ s, entry s → Core.Exec step inside (post s) s)
    (valid : ∀ s t, related s t → entry s ∧ entry t)
    (agree : ∀ s t u v, related s t → post s u → post t v → o.Agree u v) :
    Noninterference step inside related o := by
  intro s t h
  obtain ⟨hs, ht⟩ := valid s t h
  exact Core.Exec.mono (fun u hu =>
    Core.Exec.mono (fun v hv => agree s t u v h hu hv) (run t ht)) (run s hs)

end NoCompiler.ISA.Armv7EM.Erasure
