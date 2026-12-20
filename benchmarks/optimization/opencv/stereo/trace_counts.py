#!/usr/bin/env python3
"""Count guest instruction slots in selected windows from QEMU 11 trace logs.

Use -d in_asm,exec,nochain -D FILE; this is intentionally for small inputs.
QEMU emits hexadecimal instruction bytes (OBJD-T) on this build.
Assumes translated blocks complete normally; timing with tracing is invalid.
"""
import argparse
import collections
import pathlib
import re

WINDOWS = {"stereo": {
    "bt_loop": (0x169100, 0x16915c),
    "left_top": (0x169964, 0x1699ec),
    "right": (0x169be0, 0x169c5c),
    "general": (0x16d070, 0x16d080),
}, "bm": {
    "bm_short_a": (0x165cc8, 0x165d10),
    "bm_short_b": (0x166fe8, 0x167030),
}, "reproject": {
    "reproject_scalar": (0x158208, 0x15821c),
    "reproject_vector": (0x1583d4, 0x1583dc),
}}

def main():
    p = argparse.ArgumentParser()
    p.add_argument("trace", type=pathlib.Path)
    p.add_argument("windows", type=pathlib.Path)
    p.add_argument("variant", choices=["orig", "opt"])
    p.add_argument("--family", choices=list(WINDOWS), default="stereo")
    args = p.parse_args()
    windows = WINDOWS[args.family]
    blocks = {}
    calls = collections.Counter()
    addr = None
    data = bytearray()
    with args.trace.open() as stream:
        for line in stream:
            if line.startswith("0x"):
                if addr is not None and data:
                    blocks[addr] = bytes(data)
                addr = int(line.split(":")[0],16)
                data.clear()
            elif line.startswith("OBJD-T:"):
                data.extend(bytes.fromhex(line.split(":")[1]))
            elif line.startswith("Trace "):
                match = re.search(r"\[[0-9a-f]+/([0-9a-f]+)/",line)
                if match:
                    calls[int(match.group(1),16)] += 1
    if addr is not None and data:
        blocks[addr] = bytes(data)
    # Derive the guest load bias from the exact instruction bytes.
    biases = set()
    marker_names = ["bt_loop"] if args.family=="stereo" else list(windows)
    for name in marker_names:
        pattern = (args.windows / (name+"."+args.variant+".bin")).read_bytes()[:16]
        biases.update(addr + block.index(pattern) - windows[name][0]
                      for addr,block in blocks.items() if pattern in block)
    if len(biases)!=1:
        raise SystemExit(f"expected one load bias, got {biases}")
    bias = biases.pop()
    for name,(start,end) in windows.items():
        hits=0
        slots=0
        for addr,block in blocks.items():
            lo=max(start+bias,addr)
            hi=min(end+bias,addr+len(block))
            if hi>lo:
                slots += (hi-lo)//4*calls[addr]
                if addr <= start+bias < addr+len(block):
                    hits += calls[addr]
        print(f"{name},{hits},{slots}")

if __name__ == "__main__":
    main()
