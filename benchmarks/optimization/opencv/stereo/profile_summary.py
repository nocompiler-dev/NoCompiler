#!/usr/bin/env python3
"""Summarize native SIGPROF samples by ELF function."""
import collections
import subprocess
import sys

symbols = []
for line in subprocess.check_output(["llvm-nm","-S","-C",sys.argv[1]],text=True).splitlines():
    parts = line.split(maxsplit=3)
    if len(parts)==4 and parts[2].lower()=="t":
        start,size = (int(n,16) for n in parts[:2])
        symbols.append((start,start+size,parts[3]))
hist = collections.Counter()
with open(sys.argv[2]) as stream:
    for line in stream:
        if line.startswith(("NC_CALIB3D_LOADED=", "NC_CALIB3D_MAPPED=", "NC_CALIB3D_SHA256=")):
            continue
        path,addr,count = line.strip().split(",")
        address = int(addr,16)
        name = path.rsplit("/",1)[-1]
        if "libopencv_calib3d" in name:
            name = next((n for lo,hi,n in symbols if lo<=address<hi),f"calib3d:{address:x}")
        hist[name] += int(count)
total = sum(hist.values())
print("samples,percent,symbol")
for name,count in hist.most_common():
    print(f'{count},{100*count/total:.2f},"{name}"')
