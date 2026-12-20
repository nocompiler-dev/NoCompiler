#!/usr/bin/env python3
"""Cortex-A76 scheduling estimates for actual extracted instruction windows."""
import os
import pathlib
import re
import subprocess
import sys

windows = pathlib.Path(sys.argv[1])
mca = os.environ.get("LLVM_MCA", "llvm-mca")
print("window,variant,instructions_per_iteration,cycles_1000_iterations,block_throughput")
for name in ("bt_loop","left_top","right","general","bounds","bm_short_a","bm_short_b","reproject_scalar","reproject_vector"):
    for variant in ("orig","opt"):
        source = windows / (name+"."+variant+".s")
        if not source.exists():
            continue
        lines = source.read_text().splitlines()
        if name in ("bt_loop","left_top","right","bm_short_a","bm_short_b"):
            while lines[-1] == "nop":
                lines.pop()  # fallthrough padding on the final iteration
        proc = subprocess.run([mca,"-mtriple=aarch64","-mcpu=cortex-a76","-iterations=1000"],
                              input="\n".join(lines)+"\n", text=True, capture_output=True, check=True)
        instructions = int(re.search(r"Instructions:\s+(\d+)",proc.stdout)[1])
        cycles = int(re.search(r"Total Cycles:\s+(\d+)",proc.stdout)[1])
        throughput = re.search(r"Block RThroughput:\s+([0-9.]+)",proc.stdout)[1]
        print(f"{name},{variant},{instructions//1000},{cycles},{throughput}")
