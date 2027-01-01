"""Compare all records (except time) and paths on the original 10,000 queries."""
import array
import os
from pathlib import Path
import struct
import subprocess
import sys

root, build = map(Path, sys.argv[1:])
data = (root / 'data/input.bin').read_bytes()
_, _, count, trace = struct.unpack_from('<4Q', data)
assert count == 10000 and trace == 0
reference = list(map(int, (root / 'data/reference-mm.txt').read_text().split()))
baseline = None
for name in ['a-rust', 'patched', 'a-blood']:
    cmd = os.getenv('RUNNER', '').split() + [build / name]
    a = array.array('Q', subprocess.check_output(cmd, input=data))
    assert list(a[:4*count:4]) == reference
    assert len(a) == 4*count + a[4*count-3]
    del a[3:4*count:4]
    if baseline is None:
        baseline = a
    assert a == baseline
    print(name, count, 'OK', flush=True)
