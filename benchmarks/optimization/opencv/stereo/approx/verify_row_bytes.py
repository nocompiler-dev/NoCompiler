#!/usr/bin/env python3
"""Check measured symbol addresses, extents, and every instruction word."""
import pathlib
import re
import struct
import subprocess
import sys
import tempfile


def verify(elf: pathlib.Path) -> list[int]:
    source = pathlib.Path(__file__).with_name("RowELF.lean").read_text()
    symbols = subprocess.check_output(["readelf", "-sW", str(elf)], text=True)
    data = elf.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 18)[0] != 183:
        raise ValueError("expected little-endian AArch64 ELF64")
    phoff = struct.unpack_from("<Q", data, 32)[0]
    entsize, count = struct.unpack_from("<HH", data, 54)
    offsets = []
    for bits, address in [(64, 0x10590), (32, 0x10690)]:
        body = re.search(rf"def row{bits}Words .*? := \[(.*?)\]", source, re.S)
        expected = b"".join(struct.pack("<I", int(word, 16)) for word in re.findall(r"0x[0-9a-f]+", body[1]))
        entries = re.findall(rf"^\s*\d+:\s+([0-9a-f]+)\s+(\d+)\s+FUNC\s+.*\bproject_row{bits}$", symbols, re.M)
        if not entries or any((int(a, 16), int(n)) != (address, len(expected)) for a, n in entries):
            raise ValueError(f"project_row{bits}: unexpected symbol address or size")
        for i in range(count):
            kind, flags, offset, vaddr, _, filesz = struct.unpack_from("<IIQQQQ", data, phoff + i * entsize)
            if kind == 1 and flags & 1 and vaddr <= address and address + len(expected) <= vaddr + filesz:
                start = offset + address - vaddr
                offsets.append(start)
                actual = data[start:start + len(expected)]
                if len(actual) != len(expected):
                    raise ValueError(f"project_row{bits}: truncated executable bytes")
                if actual != expected:
                    mismatch = next(i for i, (a, b) in enumerate(zip(actual, expected)) if a != b)
                    raise ValueError(f"project_row{bits}: byte mismatch at 0x{address + mismatch:x}")
                break
        else:
            raise ValueError(f"project_row{bits}: no executable file mapping")
        print(f"project_row{bits}: {len(expected)} bytes verified at 0x{address:x}")
    return offsets


if __name__ == "__main__":
    try:
        elf = pathlib.Path(sys.argv[1])
        offsets = verify(elf)
        if "--test-mutation" in sys.argv[2:]:
            # Independently flip a vector FDIV byte in each symbol.
            for offset, base, address in zip(offsets, (0x10590, 0x10690), (0x105D8, 0x106C8)):
                data = bytearray(elf.read_bytes())
                data[offset + address - base] ^= 1
                with tempfile.TemporaryDirectory(prefix="stereo-row-mutated-") as directory:
                    mutated = pathlib.Path(directory) / "project.so"
                    mutated.write_bytes(data)
                    try:
                        verify(mutated)
                    except ValueError as error:
                        if f"byte mismatch at {address:#x}" not in str(error):
                            raise
                        print(f"mutation rejected: {error}")
                    else:
                        raise ValueError("mutated ELF unexpectedly accepted")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
