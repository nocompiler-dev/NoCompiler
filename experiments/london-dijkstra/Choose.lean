import Lean.Elab.Command
import Lean.Util.CollectAxioms
import NoCompiler.ISA.AArch64.Rel.Infer
import NoCompiler.ISA.AArch64.Rel.Hand
import NoCompiler.ISA.AArch64.Rel.Frame
import NoCompiler.ISA.AArch64.Rel.SigPre
import NoCompiler.ISA.AArch64.Rel.DagRun
import NoCompiler.ISA.AArch64.Rel.SameCall
import NoCompiler.ISA.AArch64.Rel.SelfCall
import NoCompiler.ISA.AArch64.Rel.SelfExplain
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness
import NoCompiler.Tactic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace RelCheck
open NoCompiler NoCompiler.Rel

def codeL : Code := ⟨0x210120#64, #[0x9100058a#32, 0xeb0e01bf#32, 0x54000063#32, 0xaa0c03ea#32, 0xaa0e03ed#32, 0xd65f03c0#32]⟩
def DL : Dom := [(0x210120, 24)]
def eL : Word := 0x210120

def codeR : Code := ⟨0x210120#64, #[0x9100058a#32, 0xeb0e01bf#32, 0x9a8c314a#32, 0x9a8e31ad#32, 0xd65f03c0#32]⟩
def DR : Dom := [(0x210120, 20)]
def eR : Word := 0x210120

def hand : HandRefs := []

def cert : Cert := { outs := [10, 13], zone := 0, fuel := 4096, search := false, table := [],   pre := [],   cuts := [] }

theorem tab_ok : TableOk cert.table := by nocompiler_table
theorem rel_ok : ISA.AArch64.Rel.checkV codeL DL eL codeR DR eR cert = true := by nocompiler_kernel
theorem partial_equiv : ISA.AArch64.Rel.PartialEquiv codeL DL eL codeR DR eR (ISA.AArch64.Rel.Pre cert)
    (ISA.AArch64.Rel.obsOf cert) := ISA.AArch64.Rel.checkV_sound rel_ok tab_ok

end RelCheck


run_cmd do
  let name := `RelCheck.partial_equiv
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {name}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("NOCOMPILER_AXIOMS " ++ report.compress)
