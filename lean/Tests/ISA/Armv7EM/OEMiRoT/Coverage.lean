import NoCompiler.Deployment.ELF.Image
import Tests.ISA.Armv7EM.OEMiRoT.Callers

/-! Control-flow audit for the H533 production build. This is an abstraction of the
boot dispatcher. It assumes the return behavior of the listed helpers, including
the indirect calls. See the guide for obligations outside the abstraction. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
open NoCompiler.Deployment.ELF.Image

abbrev reset : Nat := 0x0c001fd8
abbrev loader : Nat := 0x0c000444
abbrev quit : Nat := 0x0c000674

def fetch (elf : Image) (pc : Nat) : Option RawInstr := do
  guard (pc % 2 == 0)
  let byte := fun a => do
    guard ((elf.segmentAt a).any fun p => p.executable && p.inFile a)
    elf.byte a
  let half := fun a => do
    return BitVec.ofNat 16 ((← byte a).toNat + 256 * (← byte (a+1)).toNat)
  let h ← half pc
  if isWidePrefix h then return .wide h (← half (pc+2))
  return .narrow h

/-- Offsets of helpers summarized as returning to the next instruction on
normal completion. Unknown targets must never silently become return edges. -/
private def helpers : List Nat :=
  [0x02e4, 0x8792, 0x87b0, 0x10e8, 0x60d0, 0x5f68, 0x0478, 0x5fe0, 0x04d0,
   0x10bc, 0x4348, 0x1bcc, 0x22e4, 0x0764, 0x0fac, 0x60b4, 0x177c, 0x1c7c,
   0x0774, 0x0fa8, 0x0e6c, 0x0ebe, 0x06c4, 0x3aec, 0x3c3c, 0x21a8, 0x3558,
   0x35c8, 0x3768, 0x35ec, 0x359c, 0x8428, 0x61e0, 0x6054,
   0x5f46, 0x61f2, 0x60f8, 0x749a, 0x74ee, 0x855c, 0x7934, 0x7956, 0x563c,
   0x75ac, 0x85e2, 0x867a, 0x6132, 0x6130, 0x7532, 0x7970, 0x7566, 0x6182,
   0x5e30, 0x58d6]

inductive Flow where
  | edges (pcs : List Nat)
  | abort
  | stop
  deriving DecidableEq, Repr

private def call (pc dst : Nat) : Flow :=
  if [(0x0c0020c8,0x0c0002ec), (0x0c000336,0x0c0051a4), (0x0c0051b6,0x0c0007e0),
      (0x0c000894,0x0c00040c), (0x0c005476,0x0c00040c), (0x0c005406,0x0c000518),
      (0x0c005344,0x0c00837c), (0x0c0083cc,0x0c007a68)].contains
      (pc,dst) then .edges [dst]
  else if dst == 0x0c0003b8 || dst == 0x0c0091a0 then .abort
  else if helpers.contains (dst - 0x0c000000) then .edges [pc + 4]
  else .stop

private def regions : List (Nat × Nat) :=
  [(0x0c001fd8,0x0c0020fe), (0x0c0002ec,0x0c00033a), (0x0c0051a4,0x0c005448),
   (0x0c005458,0x0c005486), (0x0c0007e0,0x0c0008a4), (0x0c00040c,loader),
   (0x0c000518,quit), (0x0c000682,0x0c000688),
   (0x0c00837c,0x0c008412), (0x0c007a68,0x0c00836c)]

private def linearIT (elf : Image) (pc : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => Id.run do
    let some raw := fetch elf pc | return false
    let some i := decodeRaw raw | return false
    if i.isBranch then return false
    match i with
    | .it .. | .sysUnsupported .. | .fpUnsupported .. => return false
    | _ => return linearIT elf (pc + raw.width) n

/-- Both outcomes of conditional branches are possible. A stop includes
unhandled control transfers and decode failures as well as the two cut points. -/
def flow (elf : Image) (pc : Nat) : Flow := Id.run do
  let some raw := fetch elf pc | return .stop
  let next := pc + raw.width
  unless regions.any (fun (lo,hi) => lo ≤ pc && next ≤ hi) do return .stop
  -- MSPLIM writes, STMDB r3,{r0,r1} and interrupt enable are assumed to fall through.
  if [(0x0c002086, RawInstr.wide 0xf383 0x880a), (0x0c000670, .wide 0xf384 0x880a),
      (0x0c000580, .wide 0xe903 0x0003), (0x0c0083e6, .wide 0xe903 0x0003),
      (0x0c002074, .narrow 0xb662)].contains (pc,raw) then return .edges [next]
  if pc == 0x0c008408 && raw == .wide 0xe8bd 0x81f0 then return .edges [0x0c005348]
  if pc == 0x0c008368 && raw == .wide 0xe8bd 0x8ff0 then return .edges [0x0c0083d0]
  let some i := decodeRaw raw | return .stop
  let target := fun (off : Int) => (BitVec.ofInt 32 (pc + 4 + off)).toNat
  match i with
  | .b off _ => return .edges [target off]
  | .bCond _ off _ => return .edges [next, target off]
  | .cbz _ _ off => return .edges [next, pc + 4 + off]
  | .bl off => return call pc (target off)
  | .blx 3 =>
    if [0x0c000310,0x0c000318,0x0c000846].contains pc then return .edges [next]
    return .stop
  | .pop .. =>
    if pc == 0x0c0008a2 && raw == .narrow 0xbd30 then return .edges [0x0c0051ba]
    return .stop
  | .it _ mask =>
    -- Only one- and two-instruction IT blocks without branches occur here.
    if mask == 8 && linearIT elf next 1 then return .edges [next]
    if mask.toNat % 8 == 4 && linearIT elf next 2 then return .edges [next]
    return .stop
  | .sysUnsupported .. | .fpUnsupported .. => return .stop
  | _ => return if i.isBranch then .stop else .edges [next]

/-- Worklist generation is untrusted. The finite closure check below is independent
of the traversal order, deduplication and fuel. -/
def discover (elf : Image) (start : Nat := reset) : List (Nat × List Nat) := Id.run do
  let mut seen := []
  let mut todo := [(start, [])]
  for _ in [:4096] do
    let (pc, parents) :: rest := todo | break
    todo := rest
    if seen.any (fun item => item.1 == pc) then continue
    seen := (pc, parents) :: seen
    if let .edges dst := flow elf pc then todo := dst.map (·, pc :: parents) ++ todo
  return seen

/-- The six file-backed spans used by the machine proofs. -/
def mismatch (elf : Image) : Option Nat := Id.run do
  for (start, stop) in [(0x0c0003dc, 0x0c00040a), (loader, 0x0c000450),
      (0x0c000470, 0x0c000478), (0x0c0004b8, 0x0c0004d0),
      (quit, 0x0c000682), (0x0c0006bc, 0x0c0006c0)] do
    for addr in [start:stop] do
      let some hw := image.fetch16 (BitVec.ofNat 32 (addr - addr % 2))
        | return some addr
      let expected := (hw.toNat >>> (8 * (addr % 2))).toUInt8
      unless (elf.segmentAt addr).any (fun p => p.executable && p.inFile addr) &&
          elf.byte addr == some expected do return some addr
  return none

def accepts (elf : Image) (pcs : List Nat) : Bool :=
  elf.cls == .elf32 && elf.kind == .exec && elf.machine == 40 &&
    (List.range 4).all (fun n =>
      elf.byte (0x0c000004 + n) == some (((reset + 1) >>> (8 * n)).toUInt8)) &&
    mismatch elf == none && elf.entry == reset + 1 && pcs.contains reset && pcs.all fun pc =>
    match flow elf pc with
    | .edges xs => !xs.isEmpty && xs.all pcs.contains
    | .abort => true
    | .stop => pc == loader || pc == quit

/-- Finite paths of arbitrary length, including any number of loop iterations.
This does not assume termination before the handoff blocks. -/
inductive Path (elf : Image) : Nat → Prop
  | start : Path elf reset
  | step {pc dst : Nat} {xs : List Nat} :
      Path elf pc → flow elf pc = .edges xs → dst ∈ xs → Path elf dst

/-- A reverse list of predecessors witnesses reachability independently
of the closure certificate. This rules out success by pruning all paths. -/
def route (elf : Image) : Nat → List Nat → Bool
  | pc, [] => pc == reset
  | pc, prev :: rest =>
    match flow elf prev with
    | .edges dst => dst.contains pc && route elf prev rest
    | _ => false

theorem route_sound {elf : Image} {pc : Nat} {parents : List Nat}
    (h : route elf pc parents = true) : Path elf pc := by
  induction parents generalizing pc with
  | nil =>
    simp [route] at h
    rw [h]
    exact .start
  | cons prev rest ih =>
    rw [route] at h
    cases he : flow elf prev <;> rw [he] at h <;> simp at h
    exact .step (ih h.2) he h.1

theorem covered {elf : Image} {pcs : List Nat} {pc : Nat}
    (ok : accepts elf pcs = true) (path : Path elf pc) (stop : flow elf pc = .stop) :
    pc = loader ∨ pc = quit := by
  simp only [accepts, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at ok
  have mem : pc ∈ pcs := by
    clear stop
    induction path with
    | start => exact ok.1.2
    | @step src dst xs _ edges hx ih =>
      have localCheck := ok.2 src ih
      rw [edges] at localCheck
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at localCheck
      exact localCheck.2 dst hx
  have localCheck := ok.2 pc mem
  rw [stop] at localCheck
  simpa using localCheck

/-- Remaining obligations on data and machine state at a reached stop.
Neither the stop address nor the occurrence of the wipe is assumed. -/
structure Inputs (p : Arguments) (s : State) : Prop where
  live : s.halted = false
  it : s.itState = 0
  literals : Literals s.mem
  target : p.rss ≠ 0x0c0003dd
  noImage : s.pc.toNat = loader → read32 s.mem 0x0c000474 = 0x0c0003dd ∧
    read32 s.mem 0x0c000470 = 0x0bf97000 ∧ p = ⟨s.regs 6, 0x0bf97000, 0, s.regs 13⟩
  normal : s.pc.toNat = quit → read32 s.mem 0x0c0006bc = 0x0c0003dd ∧
    aligned32 (s.regs 8) 4 ∧ p = ⟨s.regs 9, read32 s.mem (s.regs 8), 1, s.regs 13⟩

def Reached (elf : Image) (p : Arguments) (s : State) : Prop :=
  Path elf s.pc.toNat ∧ flow elf s.pc.toNat = .stop ∧ Inputs p s

theorem atCaller {elf : Image} {pcs : List Nat} {p : Arguments} {s : State}
    (ok : accepts elf pcs = true) (h : Reached elf p s) : Caller p s := by
  obtain ⟨path, stop, data⟩ := h
  have atAddr (pc : Addr32) (he : s.pc.toNat = pc.toNat) : s = atPc s pc := by
    have hp : s.pc = pc := BitVec.eq_of_toNat_eq he
    simp [atPc, ← hp, ← data.live, ← data.it]
  refine ⟨data.literals, data.target, ?_⟩
  rcases covered ok path stop with h | h
  · exact .inl ⟨atAddr _ h, data.noImage h⟩
  · exact .inr ⟨atAddr _ h, data.normal h⟩

theorem all_stops_zeroization {elf : Image} {pcs : List Nat} {p : Arguments} {s : State}
    (ok : accepts elf pcs = true) (h : Reached elf p s) :
    Core.Exec (Step .base image Perm32.top) Inside (Result p) s :=
  caller_zeroization p s (atCaller ok h)

theorem all_stops_noninterference {elf : Image} {pcs : List Nat} (p : Arguments)
    (ok : accepts elf pcs = true) :
    Erasure.Noninterference (Step .base image Perm32.top) Inside
      (fun s t => Reached elf p s ∧ Reached elf p t) observed :=
  fun s t h => caller_noninterference p s t ⟨atCaller ok h.1, atCaller ok h.2⟩

/-! Small decoder regressions run in the default test build without a vendor ELF. -/
private def fragment (pc : Nat) (bytes : Array UInt8) : Image :=
  { bytes := ⟨bytes⟩, cls := .elf32, kind := .exec, machine := 40, entry := reset + 1
    phdrs := [⟨1, 5, 0, pc, pc, bytes.size, bytes.size⟩] }

-- The two main dispatch calls and the early loader call must enter their
-- callees. Treating these like ordinary returning helpers loses the handoff.
example : flow (fragment 0x0c005406 #[0xfb,0xf7,0x87,0xf8]) 0x0c005406 =
    .edges [0x0c000518] := by decide +kernel
example : flow (fragment 0x0c005476 #[0xfa,0xf7,0xc9,0xff]) 0x0c005476 =
    .edges [0x0c00040c] := by decide +kernel
example : flow (fragment 0x0c000894 #[0xff,0xf7,0xba,0xfd]) 0x0c000894 =
    .edges [0x0c00040c] := by decide +kernel

-- A conditional branch has two successors. An unexpected BX and an
-- incomplete wide instruction both stop exploration and require review.
example : flow (fragment 0x0c000442 #[0xec,0xd1]) 0x0c000442 =
    .edges [loader,0x0c00041e] := by decide +kernel
example : flow (fragment reset #[0x38,0x47]) reset = .stop := by decide +kernel
example : flow (fragment reset #[0xfb,0xf7]) reset = .stop := by decide +kernel

#print axioms all_stops_zeroization
#print axioms all_stops_noninterference
end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
