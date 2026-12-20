import Lean
import NoCompiler.ISA.AArch64.Rel.ExactVec
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace RelCheck
open NoCompiler NoCompiler.Rel

def codeL : Code := ⟨0x16d070#64, #[0x4e770e10#32, 0x4e770e52#32, 0x4e706e30#32, 0x3ce96a91#32]⟩
def DL : Dom := [(0x16d070, 16)]
def eL : Word := 0x16d070

def codeR : Code := ⟨0x16d070#64, #[0x4e770e10#32, 0x4e706e30#32, 0x4e770e52#32, 0x3ce96a91#32]⟩
def DR : Dom := [(0x16d070, 16)]
def eR : Word := 0x16d070


def cert : Cert := { outs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], zone := 0, exits := [0x16d080#64], pre := [], cuts := [] }
theorem full_observations_ok :
    NoCompiler.ISA.AArch64.Rel.ExactVec.checkFixed codeL DL eL codeR DR eR cert = true := by decide +kernel

theorem full_observations : NoCompiler.ISA.AArch64.Rel.ExactVec.FixedEquivalence codeL DL eL codeR DR eR := NoCompiler.ISA.AArch64.Rel.ExactVec.checkFixed_sound full_observations_ok

end RelCheck


run_cmd do
  let name := `RelCheck.full_observations
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {name}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("NOCOMPILER_AXIOMS " ++ report.compress)
