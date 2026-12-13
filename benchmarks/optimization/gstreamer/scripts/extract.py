#!/usr/bin/env python3
"""Re-assemblable .s for a function of an ELF that calls or tail-calls other functions of the same file
(../nav2/scripts/extract.py, plus calls): a branch outside the function becomes `.L<name>_0 + OFFSET`, a
PC-relative branch the assembler resolves, so scripts/patch.py can place the candidate at START unchanged.
usage: extract.py LIB START SIZE NAME > out.s"""
import re, subprocess, sys
lib, start, size, name = sys.argv[1], int(sys.argv[2], 0), int(sys.argv[3], 0), sys.argv[4]
dis = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", f"--start-address={start}",
                      f"--stop-address={start+size}", lib], capture_output=True, text=True).stdout
ins = []
for l in dis.splitlines():
    m = re.match(r"\s+([0-9a-f]+):\s+(\S+)\s*([^<]*)(<([^>]*)>)?", l)
    if m: ins.append((int(m.group(1), 16), m.group(2), m.group(3).strip(), m.group(5)))
targets, out = {0}, []
for a, op, ops, sym in ins:
    if op in ("b", "bl", "cbz", "cbnz", "tbz", "tbnz") or op.startswith("b."):
        t = int(ops.split(",")[-1].strip(), 16)
        head = ops.split(",")[:-1]
        if start <= t < start + size:
            targets.add(t - start); dst = f".L{name}_{t-start:x}"
        else:
            dst = f".L{name}_0 + {t-start:#x}" + (f"  // {sym}" if sym else "")
        ops = ", ".join([h.strip() for h in head] + [dst])
    elif op in ("adr", "adrp") or "ldr" in op and "#0x" in ops and "[" not in ops: sys.exit(f"pc-relative data at {a:#x}")
    out.append((a, op, ops))
print(f"    .text\n    .globl {name}\n    .p2align 2\n    .type {name},%function\n{name}:")
for a, op, ops in out:
    if a - start in targets: print(f".L{name}_{a-start:x}:")
    print(f"    {op} {ops}")
print(f"    .size {name}, .-{name}")
