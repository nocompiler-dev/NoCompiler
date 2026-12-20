#!/usr/bin/env python3
"""Bind the local Lean code arrays to executable ELF bytes and check patch layout.

This is a host-side byte audit, not a Lean deployment theorem.
"""
import argparse
import pathlib
import re
import struct
from patch_stereo import offset

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("original", type=pathlib.Path)
    parser.add_argument("patched", type=pathlib.Path)
    parser.add_argument("--certs", nargs="*", default=[])
    parser.add_argument("--windows", nargs="*", default=[])
    args = parser.parse_args()
    left = args.original.read_bytes()
    right = args.patched.read_bytes()
    if len(left) != len(right):
        raise SystemExit("different file lengths")
    allowed = []
    for name in args.certs:
        cert = (pathlib.Path(__file__).parent/"certs"/(name+".lean")).read_text()
        ranges = []
        for symbol, data in [("L",left),("R",right)]:
            match = re.search(rf"def code{symbol} : Code := ⟨(0x[0-9a-f]+)#64, #\[(.*?)\]⟩", cert)
            if not match:
                raise SystemExit(f"missing code{symbol}: {name}")
            address = int(match[1],16)
            words = [int(w,16) for w in re.findall(r"(0x[0-9a-f]+)#32", match[2])]
            raw = struct.pack("<"+"I"*len(words), *words)
            off = offset(data,address,len(raw))
            if data[off:off+len(raw)] != raw:
                raise SystemExit(f"certificate byte mismatch: {name} {symbol}")
            ranges.append((off,off+len(raw)))
        assert ranges[0] == ranges[1]
        allowed.append(ranges[0])
        print(f"{name}: both code arrays match executable bytes")
    for window in args.windows:
        start,end = map(lambda s:int(s,0),window.split(":"))
        o = offset(left,start,end-start)
        if offset(right,start,end-start) != o:
            raise SystemExit("different segment mapping")
        allowed.append((o,o+end-start))
    previous = 0
    for start,end in sorted(allowed):
        if start < previous:
            raise SystemExit("overlapping windows")
        if left[previous:start] != right[previous:start]:
            raise SystemExit("unexpected changes outside windows")
        previous=end
    if left[previous:] != right[previous:]:
        raise SystemExit("unexpected changes outside windows")
    print("All bytes and ELF metadata outside listed windows match.")

if __name__ == "__main__":
    main()
