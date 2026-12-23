import Tests.ISA.Armv7EM.OEMiRoT.Boot

/-! Regression cases for edge checks, including edits that preserve fallthrough
and therefore cannot be detected by control-flow closure alone. -/
namespace NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage

-- MOV r6,r0 and MOV r6,r1 differ only in the vector source.
example : transfer ⟨0x0c00051c, #[0x4606]⟩ 0x0c00051c .argument = true := by decide +kernel
example : transfer ⟨0x0c00051c, #[0x460e]⟩ 0x0c00051c .argument = false := by decide +kernel

-- The two services occupy different offsets in the same table.
example : transfer ⟨0x0c000414, #[0x699e]⟩ 0x0c000414 .loaderRSS = true := by decide +kernel
example : transfer ⟨0x0c000414, #[0x695e]⟩ 0x0c000414 .loaderRSS = false := by decide +kernel

-- STR.W r6,[r8] must save the observed value. A store from r5 has the
-- same address and successor but does not carry the vector argument.
example : transfer ⟨0x0c00065a, #[0xf8c8,0x6000]⟩ 0x0c00065a .slot = true := by decide +kernel
example : transfer ⟨0x0c00065a, #[0xf8c8,0x5000]⟩ 0x0c00065a .slot = false := by decide +kernel

-- A fixed-width platform summary cannot be reused for arbitrary bytes.
example : platformOK ⟨0x0c000670, #[0xbf00,0xbf00]⟩ 0x0c000670 = false := by decide +kernel

-- A return needs a saved target even though its encoding is known.
example : (Instr.pop 0x8030 2).direct 0x0c0008a2 = none := by decide +kernel
example : predict ⟨0x0c0008a2, #[0xbd30]⟩ 0x0c0008a2 (.restore 0x0c0051ba) =
    none := by decide +kernel

-- Main may enter boot_go only at its PUSH. The nested call keeps the outer frame.
example : layouts[1].edge 0x0c005344 0x0c00837c = true := by decide
example : layouts[1].edge 0x0c005344 0x0c008380 = false := by decide
example : layouts[1].edge 0x0c0083cc 0x0c007a68 = true := by decide
example : layouts[1].live 0x0c008368 = true := by decide
example : layouts[2].edge 0x0c0083cc 0x0c007a6c = false := by decide
example : layouts[0].edge 0x0c0051b6 0x0c0008a2 = false := by decide

-- Changing IT NE to IT EQ must invalidate the checked helper.
example : gpioOK ⟨0x0c003c3c, #[0x6900,0x4008,0x3800,0xbf18,0x2001,0x4770]⟩ = true :=
  by decide +kernel
example : gpioOK ⟨0x0c003c3c, #[0x6900,0x4008,0x3800,0xbf08,0x2001,0x4770]⟩ = false :=
  by decide +kernel

-- All three epilogues must release exactly their local allocation.
example : layouts[0].balance ⟨0x0c0008a0, #[0xb009]⟩ 0x0c0008a0 0x0c0008a2 = true :=
  by decide +kernel
example : layouts[0].balance ⟨0x0c0008a0, #[0xb008]⟩ 0x0c0008a0 0x0c0008a2 = false :=
  by decide +kernel
example : layouts[1].balance ⟨0x0c008406, #[0xb009]⟩ 0x0c008406 0x0c008408 = false :=
  by decide +kernel
example : layouts[2].balance ⟨0x0c008366, #[0xb064]⟩ 0x0c008366 0x0c008368 = false :=
  by decide +kernel

-- At depth 36 the saved LR starts at SP + 44. STRD at +40 crosses into it.
example : layouts[0].separate ⟨0x0c000824, #[0x930a]⟩ 0x0c000824 = true := by decide +kernel
example : layouts[0].separate ⟨0x0c000824, #[0x930b]⟩ 0x0c000824 = false := by decide +kernel
example : layouts[0].separate ⟨0x0c00086e, #[0xe9cd,0x500a]⟩ 0x0c00086e = false :=
  by decide +kernel

-- In context_boot_go the outer link is at +500, the inner one at +436.
example : layouts[1].separate ⟨0x0c007a76, #[0x907d]⟩ 0x0c007a76 = false := by decide +kernel
example : layouts[2].separate ⟨0x0c007a76, #[0x907d]⟩ 0x0c007a76 = true := by decide +kernel
example : layouts[2].separate ⟨0x0c007a76, #[0x906d]⟩ 0x0c007a76 = false := by decide +kernel

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
