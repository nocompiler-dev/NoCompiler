"""Summarize the paired measurements emitted by unzip.py."""
import csv
import sys
from collections import defaultdict
from statistics import median

groups = defaultdict(list)
with open(sys.argv[1], newline="") as f:
    for row in csv.DictReader(f):
        groups[row["archive"]].append((int(row["original_ns"]), int(row["patched_ns"])))

print("Archive | Original ms | Patched ms | Paired speedup | Faster pairs")
for name, pairs in groups.items():
    original, patched = zip(*pairs)
    ratios = [a / b for a, b in pairs]
    print(f"{name} | {median(original) / 1e6:.2f} | {median(patched) / 1e6:.2f} | "
          f"{median(ratios):.2f}× | {sum(r > 1 for r in ratios)}/{len(pairs)}")
