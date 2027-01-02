"""Run with taskset -c 4 python3 benchmarks/optimization/unzip/native/unzip.py WORK."""
import csv
import subprocess
import sys
import tempfile
import time
import zipfile
from pathlib import Path

work = Path(sys.argv[1]).resolve()
programs = [work / "build-generic/unzip", work / "fast"]
writer = csv.writer(sys.stdout, lineterminator="\n")
writer.writerow(["archive", "pair", "first", "original_ns", "patched_ns"])
for name in ("text", "binary", "stored", "many", "odd"):
    archive = work / "in" / f"{name}.zip"
    with zipfile.ZipFile(archive) as z:
        expected = {n: z.read(n) for n in z.namelist()}
    for pair in range(-3, 0 if name == "odd" else 40):
        times = [0, 0]
        for i in (pair % 2, 1 - pair % 2):
            with tempfile.TemporaryDirectory(dir=work) as out:
                args = [programs[i], "-qq", "-o", archive, "-d", out]
                start = time.perf_counter_ns()
                subprocess.run(args, check=True)
                times[i] = time.perf_counter_ns() - start
                actual = {p.relative_to(out).as_posix(): p.read_bytes()
                          for p in Path(out).rglob("*") if p.is_file()}
                if actual != expected:
                    raise ValueError(f"Extraction mismatch: {name}, {pair}, {programs[i]}")
        if pair >= 0:
            writer.writerow([name, pair, "patched" if pair % 2 else "original", *times])
