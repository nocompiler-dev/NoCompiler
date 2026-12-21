#!/usr/bin/env python3
"""Verify the measured OpenCV reprojection loop words, including control flow."""
import hashlib
import pathlib
import re
import struct
import subprocess
import sys
import tempfile

SYMBOL = "_ZN2cv18reprojectImageTo3DERKNS_11_InputArrayERKNS_12_OutputArrayES2_bi"
SHA256 = "dc2ce81bd85d051241545fbd77862e6a016b5888159a07e2bd239adc43b67733"


def verify(elf: pathlib.Path) -> int:
    data = elf.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 18)[0] != 183:
        raise ValueError("expected little-endian AArch64 ELF64")
    symbols = subprocess.check_output(["readelf", "-sW", str(elf)], text=True)
    entries = re.findall(rf"^\s*\d+:\s+([0-9a-f]+)\s+(\d+)\s+FUNC\s+.*\b{SYMBOL}$", symbols, re.M)
    if not entries or any((int(a, 16), int(n)) != (0x157AE0, 3148) for a, n in entries):
        raise ValueError("unexpected reprojectImageTo3D address or size")
    words = pathlib.Path(__file__).with_name("CanonicalELF.lean").read_text()
    phoff = struct.unpack_from("<Q", data, 32)[0]
    entsize, count = struct.unpack_from("<HH", data, 54)
    scalar_offset = None
    for name, address in [("standardScalarWords", 0x1581C0), ("standardVectorWords", 0x15838C),
                          ("standardVectorExitWords", 0x158460), ("standardScalarEntryWords", 0x1581A8)]:
        body = re.search(rf"def {name} .*? := \[(.*?)\]", words, re.S)
        expected = b"".join(struct.pack("<I", int(word, 16)) for word in re.findall(r"0x[0-9a-f]+", body[1]))
        for i in range(count):
            kind, flags, offset, vaddr, _, filesz = struct.unpack_from("<IIQQQQ", data, phoff + i * entsize)
            if kind == 1 and flags & 1 and vaddr <= address and address + len(expected) <= vaddr + filesz:
                start = offset + address - vaddr
                if name == "standardScalarWords":
                    scalar_offset = start
                actual = data[start:start + len(expected)]
                if actual != expected:
                    mismatch = next(i for i, (a, b) in enumerate(zip(actual, expected)) if a != b)
                    raise ValueError(f"{name}: byte mismatch at 0x{address + mismatch:x}")
                break
        else:
            raise ValueError(f"{name}: no executable file mapping")
        print(f"{name}: {len(expected)} bytes verified at 0x{address:x}")
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("measured OpenCV ELF SHA-256 mismatch")
    assert scalar_offset is not None
    return scalar_offset


if __name__ == "__main__":
    try:
        elf = pathlib.Path(sys.argv[1])
        offset = verify(elf)
        if "--test-mutation" in sys.argv[2:]:
            data = bytearray(elf.read_bytes())
            data[offset + (0x158218 - 0x1581C0)] ^= 1
            with tempfile.TemporaryDirectory(prefix="stereo-canonical-mutated-") as directory:
                mutated = pathlib.Path(directory) / "calib3d.so"
                mutated.write_bytes(data)
                try:
                    verify(mutated)
                except ValueError as error:
                    if "byte mismatch at 0x158218" not in str(error):
                        raise
                    print(f"mutation rejected: {error}")
                else:
                    raise ValueError("mutated ELF unexpectedly accepted")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
