import Tests.ISA.Armv7EM.OEMiRoT.Boot

open NoCompiler.Deployment.ELF.Image
open NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

private def hexAddr (pc : Nat) := "0x" ++ String.ofList (Nat.toDigits 16 pc)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one H533 OEMiRoT ELF path")
  let some elf := parse (← IO.FS.readBinFile path) | throw (IO.userError "Invalid ELF")
  if let some addr := mismatch elf then
    throw (IO.userError s!"OEMiRoT image mismatch at {hexAddr addr}")
  let nodes := discover elf
  let pcs := nodes.map Prod.fst
  unless accepts elf pcs do
    for pc in pcs do
      if flow elf pc == .stop && pc != loader && pc != quit then
        throw (IO.userError s!"Unclassified stop at {hexAddr pc}")
    throw (IO.userError "Wrong ELF profile, reset entry or incomplete boot graph")
  unless audit elf pcs do
    let c := linked elf
    unless inlineOK c do throw (IO.userError "Unexpected helper body")
    unless layouts.all (·.check c) do throw (IO.userError "Unexpected call or stack layout")
    unless poolOK elf do throw (IO.userError "Wrong flash literal or writable pool")
    unless sameSuffix c do throw (IO.userError "Linked erasure instructions differ")
    for pc in pcs do
      unless checkPC elf c pc do
        throw (IO.userError s!"Instruction and CFG disagree at {hexAddr pc}")
    for pc in pcs do
      let addr := BitVec.ofNat 32 pc
      if let .edges xs := flow elf pc then
        unless ready c addr && xs.all (controlOK c addr) do
          throw (IO.userError s!"ITSTATE mismatch at {hexAddr pc}")
        unless xs.all (anchorEdge c addr) && xs.all (stackEdge c addr) do
          throw (IO.userError s!"Absolute address provenance failed at {hexAddr pc}")
        unless xs.all (routeEdge c addr) do
          throw (IO.userError s!"Boot route or exit SP mismatch at {hexAddr pc}")
        unless storeOK c addr && xs.all (aliasEdge c addr) do
          throw (IO.userError s!"Stack pointer provenance failed at {hexAddr pc}")
      unless frameCheck elf c pc do throw (IO.userError s!"Invalid stack frame, SP adjustment or saved LR write at {hexAddr pc}")
      unless dataCheck elf c pc do
        throw (IO.userError s!"Argument provenance failed at {hexAddr pc}")
    throw (IO.userError "Boot certificate rejected")
  let c := linked elf
  let mut derived := 0
  let mut direct := 0
  let mut fixed := 0
  let mut dynamic := 0
  for pc in pcs do
    let addr := BitVec.ofNat 32 pc
    let .edges xs := flow elf pc | continue
    unless layouts.any (fun l => l.live pc && xs.any l.live) do continue
    unless mode c addr == .single do continue
    let some i := c.instr addr | continue
    match i with
    | .str .. | .strd .. | .stm .. | .push .. =>
      if (storeAt pc).isSome then derived := derived + 1
      else if (stackWrite i).isSome then direct := direct + 1
      else if (fixedStore pc i).isSome then fixed := fixed + 1
      else dynamic := dynamic + 1
    | _ => pure ()
  IO.println "Checked instruction successors, ITSTATE, stack depths, flash literals and argument provenance."
  IO.println s!"With saved LR live, checked {direct} direct stack stores and {derived} stores through SP-derived registers."
  IO.println s!"Checked {fixed} stores through registers with statically proven addresses."
  IO.println s!"{dynamic} other ordinary store sites still require runtime non-overlap evidence."
  IO.println s!"Matched six proof spans and checked closure at {pcs.length} locations."
  -- Pin the dispatch edges and the three update calls used as waypoints.
  for (site, dst) in [(0x0c000894,0x0c00040c), (0x0c005476,0x0c00040c),
      (0x0c005406,0x0c000518), (0x0c00814c,0x0c005e30), (0x0c00817c,0x0c0058d6),
      (0x0c0080c4,0x0c007970)] do
    let some (.bl off) := (fetch elf site).bind NoCompiler.ISA.Armv7EM.decodeRaw
      | throw (IO.userError s!"Missing call at {hexAddr site}")
    unless Int.ofNat site + 4 + off == Int.ofNat dst do
      throw (IO.userError s!"Unexpected call target at {hexAddr site}")
  for (name, points) in [
      ("init to loader", [0x0c000894, loader]),
      ("main to loader", [0x0c005476, loader]),
      ("main to quit", [0x0c005406, quit]),
      ("encrypted update to quit", [0x0c00814c,0x0c00817c,0x0c0080c4,0x0c005406,quit])] do
    let mut prev := reset
    let mut parents := []
    for pc in points do
      let paths := if prev == reset then nodes else discover elf prev
      let some segment := paths.lookup pc
        | throw (IO.userError s!"Missing {name} route to {hexAddr pc}")
      parents := segment ++ parents
      prev := pc
    unless route elf prev parents do
      throw (IO.userError s!"Invalid {name} route")
    IO.println s!"Checked abstract route from reset through {name} ({parents.length} edges)."
