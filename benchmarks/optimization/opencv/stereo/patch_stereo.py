#!/usr/bin/env python3
"""Patch exact instruction windows in the pinned AArch64 library.

Original windows are extracted from the ELF and reassembled byte-for-byte.
Each candidate is the same size and all branches stay inside its window.
"""
import argparse
import hashlib
import pathlib
import re
import struct
import subprocess

BASE_SHA = "dc2ce81bd85d051241545fbd77862e6a016b5888159a07e2bd239adc43b67733"
# Hash each entire containing function, including the surrounding control flow.
CONTEXT = [
    (0x168680, 0xe60, "1441212f274ba4edfd351628d903c903ed0d73240bc41c74c721f89e7450210c"),
    (0x169500, 0xab8, "34ec0f3ee67ee38a23ad5a237401e6ceef60a56965c4965811fc2887cb347a57"),
    (0x16c060, 0x2380, "837678f43ab692ba8d0d611f626635e0ca8d85dbc08f9e3ccf27f15267f1d790"),
    (0x1610a0, 0x6f04, "4291898de75dbe095640bb61bd740734b9df094eb10c664db9e3203f761fc8dd"),
    (0x157ae0, 0xc4c, "9c3cfe5db044a51fdbbb33aa1110816385fd69e8a6af909199227455cfd7a228"),
]

def command(*args):
    return subprocess.check_output(args, text=True)

def assemble(code, directory, name):
    source = directory / (name + ".s")
    obj = directory / (name + ".o")
    raw = directory / (name + ".bin")
    source.write_text(".text\n.globl window\nwindow:\n.Lwindow:\n" + code)
    subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", str(source), "-o", str(obj)], check=True)
    if "R_AARCH64" in command("llvm-readelf", "-r", str(obj)):
        raise ValueError(f"unresolved relocations in {source}")
    subprocess.run(["llvm-objcopy", "-O", "binary", "-j", ".text", str(obj), str(raw)], check=True)
    return raw.read_bytes()

def offset(data, address, size):
    phoff = struct.unpack_from("<Q", data, 32)[0]
    entsize, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        typ, flags, off, va, _, filesz, _, _ = struct.unpack_from("<IIQQQQQQ", data, phoff+i*entsize)
        if typ == 1 and flags & 1 and va <= address and address+size <= va+filesz:
            return off+address-va
    raise ValueError("window outside executable PT_LOAD")

def extract(path, start, end):
    output = command("llvm-objdump", "-d", "--no-show-raw-insn",
                     f"--start-address={start}", f"--stop-address={end}", str(path))
    code = []
    for line in output.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(\S+)\s*(.*?)\s*$", line)
        if not match:
            continue
        addr, op, args = match.groups()
        if op.startswith("b."):
            if int(args.split()[0],16) != start:
                raise ValueError(f"unexpected branch target at {addr}")
            args = ".Lwindow"
        code.append(op + (" " + args if args else ""))
    if len(code)*4 != end-start:
        raise ValueError(f"incomplete instruction window {start:#x}:{end:#x}")
    return code

def replace(code, old, new):
    index = code.index(old)
    code[index:index+1] = new

def make_windows():
    # BT loop control: issue the comparison before the independent pointer
    # increment, without changing the flags or any register values.
    yield "bt_control", 0x16914c, 0x169158, lambda c: [c[0], c[2], c[1]]

    # BT scalar interval bounds: use one compare for both min and max.
    # The final flags and every register match the original.
    def bounds(c):
        c.remove("cmp w8, w13")
        c.remove("csel w8, w8, w13, hi")
        c.insert(2, "csel w8, w8, w13, lo")
        return c + ["nop"]
    yield "bounds", 0x1690b0, 0x1690d0, bounds

    # BT: move the shift before widening, using an 8-bit shift count.
    yield "bt_shift", 0x168f78, 0x168f7c, lambda c: ["dup v5.16b, w8"]
    def bt(c):
        replace(c, "ushll v19.8h, v18.8b, #0", ["ushl v18.16b, v18.16b, v5.16b", "ushll v19.8h, v18.8b, #0"])
        c.remove("ushl v19.8h, v19.8h, v5.8h")
        c.remove("ushl v18.8h, v18.8h, v5.8h")
        return c + ["nop"]
    yield "bt_loop", 0x169100, 0x16915c, bt

    # Independent signed minima and saturating additions can issue in either order.
    yield "left_schedule", 0x16997c, 0x169984, lambda c: [c[1], c[0]]
    yield "right_schedule", 0x169bf8, 0x169c00, lambda c: [c[1], c[0]]

    # 3-way left/top: the common cost vector is read twice. BufferArea
    # supplies separate cost and horizontal output buffers.
    def left(c):
        c.remove("ldr q18, [x17], #16")
        replace(c, "ext v19.16b, v7.16b, v2.16b, #2", ["ext v18.16b, v7.16b, v2.16b, #2"])
        replace(c, "smin v17.8h, v17.8h, v19.8h", ["smin v17.8h, v17.8h, v18.8h"])
        replace(c, "smin v19.8h, v7.8h, v1.8h", ["smin v18.8h, v7.8h, v1.8h"])
        replace(c, "smin v17.8h, v17.8h, v19.8h", ["smin v17.8h, v17.8h, v18.8h"])
        replace(c, "sqadd v17.8h, v18.8h, v17.8h", ["sqadd v17.8h, v19.8h, v17.8h"])
        # Keep pointer update; fold it into the first load (previously non-writeback).
        replace(c, "ldr q19, [x17]", ["ldr q19, [x17], #16"])
        return c + ["nop"]
    yield "left_top", 0x169964, 0x1699ec, left

    # 3-way right: select the new index when the cost equals the running min.
    # Indices are nonnegative signed shorts, so the original saturated
    # subtract/add implements exactly this select for supported D.
    def right(c):
        c.remove("sqsub v16.8h, v16.8h, v2.8h")
        c.remove("and v7.16b, v7.16b, v16.16b")
        replace(c, "sqadd v2.8h, v2.8h, v7.8h", ["bit v2.16b, v16.16b, v7.16b"])
        return c + ["nop", "nop"]
    yield "right", 0x169be0, 0x169c5c, right

    # StereoBM short SAD update: with preFilterCap<=31, SADWindowSize<=21,
    # byte difference <=62 and horizontal sum <=1302. No saturation occurs.
    # Widening subtract computes a signed delta, which is added modulo 2^16.
    def bm(c):
        start = c.index("ushll v20.8h, v16.8b, #0")
        end = c.index("sqsub v16.8h, v16.8h, v17.8h") + 1
        c[start:end] = [
            "usubl v20.8h, v16.8b, v17.8b",
            "usubl2 v16.8h, v16.16b, v17.16b",
            "add v18.8h, v18.8h, v20.8h",
            "add v16.8h, v19.8h, v16.8h",
        ]
        return c + ["nop"]*4
    yield "bm_short_a", 0x165cc8, 0x165d10, bm
    yield "bm_short_b", 0x166fe8, 0x167030, bm

    # Float-output scalar reprojection: start the independent divide earlier,
    # preserving the operands, rounding, conversions and all results.
    def reproject(c):
        div = c.pop(c.index("fdiv d27, d9, d27"))
        return [div] + c
    yield "reproject_scalar", 0x158208, 0x15821c, reproject
    yield "reproject_vector", 0x1583d4, 0x1583dc, lambda c: [c[1], c[0]]

    # Five/eight-path loop: schedule independent signed minimum earlier.
    def general(c):
        a = c.index("sqadd v18.8h, v18.8h, v23.8h")
        b = c.index("smin v16.8h, v17.8h, v16.8h")
        c[a], c[b] = c[b], c[a]
        return c
    yield "general", 0x16d070, 0x16d080, general

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("original", type=pathlib.Path)
    parser.add_argument("patched", type=pathlib.Path)
    parser.add_argument("artifacts", type=pathlib.Path)
    parser.add_argument("--allow-rebuilt", action="store_true", help="accept a different ELF hash only with identical containing function bytes at the recorded addresses")
    parser.add_argument("--mutate-right", action="store_true", help="intentionally invert the right-index mask for a negative test")
    parser.add_argument("--only", nargs="+", default=["bt", "left_top", "right", "general"], choices=["bounds", "bt_control", "bt", "left_top", "right", "general", "left_schedule", "right_schedule", "bm", "reproject"])
    args = parser.parse_args()
    for a, b in (("bt", "bt_control"), ("left_top", "left_schedule"), ("right", "right_schedule")):
        if a in args.only and b in args.only:
            parser.error(f"{a} and {b} overlap")
    if args.original.resolve() == args.patched.resolve():
        parser.error("the input ELF and patched copy must be different files")
    if args.mutate_right and "right" not in args.only:
        parser.error("--mutate-right requires the right candidate")
    data = bytearray(args.original.read_bytes())
    digest = hashlib.sha256(data).hexdigest()
    if digest != BASE_SHA and not args.allow_rebuilt:
        raise SystemExit(f"unexpected baseline SHA256 {digest}")
    for address, size, expected in CONTEXT:
        off = offset(data, address, size)
        if hashlib.sha256(data[off:off+size]).hexdigest() != expected:
            raise SystemExit(f"containing function mismatch at {address:#x}")
    print("original SHA256", digest)
    args.artifacts.mkdir(parents=True, exist_ok=True)
    for name, start, end, transform in make_windows():
        group = name
        if name in ("bt_shift", "bt_loop"):
            group = "bt"
        elif name.startswith("bm_short_"):
            group = "bm"
        elif name.startswith("reproject_"):
            group = "reproject"
        if args.only and group not in args.only:
            continue
        orig = extract(args.original, start, end)
        cand = transform(orig.copy())
        if args.mutate_right and name == "right":
            replace(cand, "bit v2.16b, v16.16b, v7.16b", ["bif v2.16b, v16.16b, v7.16b"])
        if len(orig) != len(cand):
            raise ValueError(f"changed instruction window size: {name}")
        a = assemble("\n".join(orig)+"\n", args.artifacts, name+".orig")
        b = assemble("\n".join(cand)+"\n", args.artifacts, name+".opt")
        off = offset(data, start, len(a))
        if len(a) != end-start or len(a) != len(b) or data[off:off+len(a)] != a:
            raise ValueError(f"original bytes or window size mismatch: {name}")
        data[off:off+len(b)] = b
        print(f"{name} {start:#x}:{end:#x} {len(a)} bytes")
    args.patched.parent.mkdir(parents=True, exist_ok=True)
    args.patched.write_bytes(data)
    args.patched.chmod(0o755)
    print("patched SHA256", hashlib.sha256(data).hexdigest())

if __name__ == "__main__":
    main()
