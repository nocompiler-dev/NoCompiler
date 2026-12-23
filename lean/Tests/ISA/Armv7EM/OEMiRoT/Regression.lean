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

-- ITT EQ covers two instructions. Replacing it with IT EQ changes the next state.
example : controlOK ⟨0x0c007b52, #[0xbf04]⟩ 0x0c007b52 0x0c007b54 = true := by decide +kernel
example : controlOK ⟨0x0c007b52, #[0xbf08]⟩ 0x0c007b52 0x0c007b54 = false := by decide +kernel
example : ready ⟨0x0c007b54, #[0xb081]⟩ 0x0c007b54 = false := by decide +kernel

-- The pointer must have the correct offset, survive the intermediate
-- instruction and be used by the actual store.
set_option maxRecDepth 8192
example : aliasEdge ⟨0x0c007c02, #[0xaa3f]⟩ 0x0c007c02 0x0c007c04 = true := by decide +kernel
example : aliasEdge ⟨0x0c007c02, #[0xaa40]⟩ 0x0c007c02 0x0c007c04 = false := by decide +kernel
example : aliasEdge ⟨0x0c007c04, #[0xe898,0x0003]⟩ 0x0c007c04 0x0c007c08 = true := by decide +kernel
example : aliasEdge ⟨0x0c007c04, #[0xf04f,0x0200]⟩ 0x0c007c04 0x0c007c08 = false := by decide +kernel
example : storeOK ⟨0x0c007c08, #[0xe883,0x0003]⟩ 0x0c007c08 = false := by decide +kernel
-- A loop back edge carries r3. A call may carry the callee-saved r8.
example : aliasEdge ⟨0x0c007d38, #[0xe78f]⟩ 0x0c007d38 0x0c007c5a = true := by decide +kernel
example : aliasEdge ⟨0x0c007d36, #[0x3301]⟩ 0x0c007d36 0x0c007d38 = false := by decide +kernel
example : aliasEdge ⟨0x0c007b8a, #[0xf7fd,0xfd57]⟩ 0x0c007b8a 0x0c007b8e = true := by decide +kernel

-- r11 holds SP + 92 across the inner routine, including predicated instructions.
example : aliasEdge ⟨0x0c007b54, #[0x2201]⟩ 0x0c007b54 0x0c007b56 = true := by decide +kernel
example : aliasEdge ⟨0x0c007b54, #[0x4693]⟩ 0x0c007b54 0x0c007b56 = false := by decide +kernel
example : storeOK ⟨0x0c008352, #[0xe88b,0x0003]⟩ 0x0c008352 = true := by decide +kernel

end NoCompiler.ISA.Armv7EM.OEMiRoT.Coverage
