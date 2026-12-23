import NoCompiler.Deployment.ELF.Image
import Tests.ISA.Armv7EM.OEMiRoT.Steps

open NoCompiler.Deployment.ELF.Image
open NoCompiler.ISA.Armv7EM.OEMiRoT

/-- Check only the two spans used by the proof. Skip the padding between them. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one H533 OEMiRoT ELF path")
  let some elf := parse (← IO.FS.readBinFile path) | throw (IO.userError "Invalid ELF")
  unless elf.cls == .elf32 && elf.kind == .exec && elf.machine == 40 do
    throw (IO.userError "Expected an ARM ELF32 executable")
  for (start, stop) in [(0x0c0003dc, 0x0c00040a), (0x0c0004b8, 0x0c0004d0)] do
    for addr in [start:stop] do
      let some hw := image.fetch16 (BitVec.ofNat 32 (addr - addr % 2))
        | throw (IO.userError "Address outside the proof image")
      let expected := (hw.toNat >>> (8 * (addr % 2))).toUInt8
      unless (elf.segmentAt addr).any (fun p => p.executable && p.inFile addr) &&
          elf.byte addr == some expected do
        throw (IO.userError s!"OEMiRoT image mismatch at 0x{Nat.toDigits 16 addr |> String.ofList}")
  IO.println "Matched both H533 OEMiRoT code spans and the two BL2 address literals."
