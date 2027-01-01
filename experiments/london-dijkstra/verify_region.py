"""Match AArch64 executable bytes to Region.lean and replay both kernel proofs."""
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "Region.lean"
ENTRY = 0x2258A8
SIZE = 88
HASHES = {
    "orig": ("a-rust", "21e028275e8b85753119e9a842897ab10dd96fff71855697ea8336904d50a1e6"),
    "opt": ("patched", "3ef9b5c331658b475cef34a9b19f02baaeb4d4e45874a23b02d75fac0c352413"),
}


def check_image(folder, side):
    name, digest = HASHES[side]
    elf = (folder / name).read_bytes()
    if elf[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", elf, 18)[0] != 183:
        raise ValueError(f"{name} is not a little-endian AArch64 ELF64 image")
    phoff = struct.unpack_from("<Q", elf, 32)[0]
    stride, count = struct.unpack_from("<HH", elf, 54)
    offsets = []
    for index in range(count):
        kind, flags, off, va, _, size = struct.unpack_from("<IIQQQQ", elf, phoff + index * stride)
        if kind == 1 and flags & 1 and va <= ENTRY and ENTRY + SIZE <= va + size:
            offsets.append(off + ENTRY - va)
    if offsets != [0x158A8]:
        raise ValueError(f"Unexpected executable segment mapping in {name}")
    line = next(x for x in SOURCE.read_text().splitlines() if x.startswith(f"def {side} : Code"))
    if f"⟨{ENTRY:#x}, #[" not in line:
        raise ValueError("Proof base changed")
    words = re.findall(r"0x([a-f0-9]+)#32", line)
    proved = b"".join(struct.pack("<I", int(w, 16)) for w in words)
    if proved != elf[offsets[0]:offsets[0] + SIZE]:
        raise ValueError(f"{name} differs from {side} in Region.lean")
    if hashlib.sha256(elf).hexdigest() != digest:
        raise ValueError(f"{name} differs from the benchmark build")
    print(f"{name} matches {side} at {ENTRY:#x} ({SIZE} bytes)", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("Usage: python3 verify_region.py BIN_DIR NOCOMPILER_ROOT")
    for side in HASHES:
        check_image(Path(sys.argv[1]), side)
    result = subprocess.run(
        ["lake", "env", "lean", "-s", "65536", str(SOURCE)],
        cwd=Path(sys.argv[2]) / "lean", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(result.stdout, end="")
    result.check_returncode()
    for theorem in ["region_total", "region_equiv"]:
        match = re.search(rf"'London\.{theorem}' depends on axioms: \[([^\]]*)\]", result.stdout)
        if not match or set(match[1].replace(" ", "").split(",")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected proof dependencies for {theorem}")
