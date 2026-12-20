#!/usr/bin/env python3
"""Tools for the verified memory-disambiguation experiment (docs/typed/mem-disambig.md).

  vmd.py hex ELF OUT              the ELF's loadable bytes as 64-bit hex words from 0x80000000
  vmd.py same-bytes A.elf B.elf F...
                                  every function F has the same bytes in both ELFs
  vmd.py table ELF OUT REGIONS... the region table of cva6/rtl/vmd_table.sv for the functions
                                  of the `--mem-regions` files, at their addresses in ELF
"""
import json
import subprocess
import sys

MEM_BASE = 0x80000000
NFN = 8
SLOTS = 8192


def symbols(elf):
    """name -> (address, size) of the function symbols."""
    out = subprocess.run(["llvm-nm", "--print-size", "--defined-only", elf],
                         check=True, capture_output=True, text=True).stdout
    syms = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] in "tT":
            syms[parts[3]] = (int(parts[0], 16), int(parts[1], 16))
    return syms


def segments(elf):
    """(address, bytes) of each loadable section with contents."""
    import tempfile, os
    out = subprocess.run(["llvm-objdump", "-h", elf], check=True, capture_output=True,
                         text=True).stdout
    segs = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 5 and parts[0].isdigit():
            name, size, vma = parts[1], int(parts[2], 16), int(parts[3], 16)
            if size == 0 or vma == 0 or name.startswith(".debug") or name in (".bss", ".comment"):
                continue
            with tempfile.TemporaryDirectory() as d:
                f = os.path.join(d, "s.bin")
                subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section", name, elf, f],
                               check=True)
                data = open(f, "rb").read()
            segs.append((vma, data))
    return segs


def cmd_hex(elf, out):
    mem = {}
    for vma, data in segments(elf):
        for i, b in enumerate(data):
            mem[vma + i] = b
    top = max(mem) + 1
    words = (top - MEM_BASE + 7) // 8
    with open(out, "w") as f:
        for w in range(words):
            v = 0
            for k in range(8):
                v |= mem.get(MEM_BASE + 8 * w + k, 0) << (8 * k)
            f.write(f"{v:016x}\n")


def fn_bytes(elf, name):
    addr, size = symbols(elf)[name]
    for vma, data in segments(elf):
        if vma <= addr and addr + size <= vma + len(data):
            return data[addr - vma: addr - vma + size]
    raise SystemExit(f"{elf}: no bytes for {name}")


def cmd_same_bytes(a, b, names):
    for n in names:
        x, y = fn_bytes(a, n), fn_bytes(b, n)
        if x != y:
            raise SystemExit(f"{n}: the bytes differ between {a} and {b}")
        print(f"{n}: {len(x)} bytes, the same")


def cmd_table(elf, out, region_files):
    syms = symbols(elf)
    fns = []
    for path in region_files:
        for f in json.load(open(path))["functions"]:
            if f["name"] in syms:
                fns.append(f)
    if len(fns) > NFN:
        raise SystemExit(f"at most {NFN} functions")
    lo = min(syms[f["name"]][0] for f in fns)
    words = [lo]
    tags = [0] * SLOTS
    for f in fns:
        addr, size = syms[f["name"]]
        assert size == f["size"], (f["name"], size, f["size"])
        words += [addr, addr + size, addr]
        for a in f["accesses"]:
            t = a["region"] or 0
            if t >= 16:
                t = 0  # more regions than the tag holds: no tag (the unverified path)
            k = (addr + a["offset"] - lo) // 2
            if not 0 <= k < SLOTS:
                raise SystemExit("the functions do not fit the table's window")
            tags[k] = t
    words += [0, 0, 0] * (NFN - len(fns))
    words += tags
    with open(out, "w") as f:
        for w in words:
            f.write(f"{w:016x}\n")
    print(f"{out}: {len(fns)} functions, {sum(1 for t in tags if t)} tagged accesses")


def main():
    cmd, *args = sys.argv[1:]
    if cmd == "hex":
        cmd_hex(*args)
    elif cmd == "same-bytes":
        cmd_same_bytes(args[0], args[1], args[2:])
    elif cmd == "table":
        cmd_table(args[0], args[1], args[2:])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
