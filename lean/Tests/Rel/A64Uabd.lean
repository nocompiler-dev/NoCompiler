import NoCompiler.ISA.AArch64.Rel.ExactVec

/-! Regression for unsigned byte absolute difference, including all 16 lanes. -/
namespace Tests.Rel.A64Uabd
open NoCompiler NoCompiler.Rel NoCompiler.ISA.AArch64.Rel

def entry : Side := entrySide 0

def stepped : Option Side := do
  let instr ← Arm64.decode 0x6e3074f0#32
  match step1 (fun o m a => .ld o m a) 0 instr entry with
  | .next s => some s
  | _ => none

/-- The actual StereoBM `uabd v16.16b,v7.16b,v16.16b` is lifted to unsigned
absolute differences, rather than subtraction or signed absolute difference. -/
theorem lift_uabd : ∀ i : Fin 16,
    (stepped.map fun s => rdL s 16 8 i.val) = some
      (vlaneT 23 0 0 (rdL entry 7 8 i.val) (rdL entry 16 8 i.val)) := by
  decide +kernel

end Tests.Rel.A64Uabd
