import NoCompiler.ISA.AArch64.Rel.ApproxWitness
import NoCompiler.Tactic

/-! Regression for four-lane FDIV versus multiplication by a rounded reciprocal.
Instruction words are from the stereo experiment's compiled AArch64 functions.
The ELF-bound version of this certificate is replayed by the benchmark script. -/
namespace Tests.Rel.A64ApproxVectorDivision
open NoCompiler NoCompiler.Rel
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def codeL : Code := ⟨0x10750#64, #[0x3dc00000#32, 0x3dc00021#32, 0x6e21fc00#32, 0x3d800040#32, 0xd65f03c0#32]⟩
def DL : Dom := [(0x10750, 20)]
def eL : Word := 0x10750

def codeR : Code := ⟨0x10570#64, #[0x1e2e1000#32, 0x4e040400#32, 0x3dc00021#32, 0x6e21fc00#32, 0x3dc00001#32, 0x6e20dc20#32, 0x3d800040#32, 0xd65f03c0#32]⟩
def DR : Dom := [(0x10570, 32)]
def eR : Word := 0x10570

def originalPre (s : Arm64.State) : Prop := ∀ f ∈ ([] : List Tm), f.B (Rel.Gen.entryEnv (M := ISA.AArch64.Rel.mach) s) = true
def originalObs : ISA.AArch64.Rel.Obs := ⟨[], 0⟩
def input (reg : Nat) (offset : Word) : Tm :=
  .ld .lwu (.mvar 0) (.rop .add (.var reg) (.lit offset))

def spec : ISA.AArch64.Rel.Approx.ASpec := {
  dbl := false
  rng := [ (input 0 0, ⟨-1296, 1296⟩), (input 1 0, ⟨10, 2560⟩),
           (input 0 4, ⟨-1296, 1296⟩), (input 1 4, ⟨10, 2560⟩),
           (input 0 8, ⟨-1296, 1296⟩), (input 1 8, ⟨10, 2560⟩),
           (input 0 12, ⟨-1296, 1296⟩), (input 1 12, ⟨10, 2560⟩) ]
  outs := [0, 4, 8, 12].map fun offset => .rop .add (.var 2) (.lit offset)
  eps := 1/10000
  vouts := [], tols := [], vtols := [] }
def hint : Option ISA.AArch64.Rel.Approx.AHint := none
set_option nocompiler.native true
def cert : Cert := { outs := [], zone := 0, fuel := 4096, search := true, table := [],   pre := [],   cuts := [] }

theorem rel_ok : ISA.AArch64.Rel.Approx.checkA codeL DL eL codeR DR eR cert spec hint = true := by nocompiler_kernel
/-- Any two finished runs from the same entry state whose declared inputs are finite floats
    within their bounds end alike, except that each declared output need only be a finite float
    within `spec.eps` of the other side's. -/
theorem approx_equiv : ISA.AArch64.Rel.Approx.ApproxEquiv codeL DL eL codeR DR eR
    originalPre originalObs spec := ISA.AArch64.Rel.Approx.checkA_sound (X := cert) rel_ok

/-- A bound tighter than the checker’s certified rounding-error budget is rejected.
This is a conservative rejection, not an assertion that every input violates it. -/
theorem rejects_zero_tolerance : ISA.AArch64.Rel.Approx.checkA codeL DL eL codeR DR eR cert
    { spec with eps := 0 } hint = false := by nocompiler_kernel

/-- The same certificate must reject a tolerance below the inferred rounding bound. -/
theorem rejects_tight_tolerance :
    ISA.AArch64.Rel.Approx.checkA codeL DL eL codeR DR eR cert
      { spec with eps := 1/1000000000 } hint = false := by nocompiler_kernel

end Tests.Rel.A64ApproxVectorDivision
