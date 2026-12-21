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


def verify(elf: pathlib.Path, caller: bool = False, core: bool = False) -> int:
    symbol = "_ZL16projectCanonicalRKN2cv3MatERS0_i" if caller else SYMBOL
    address_size = (0x1028940, 1816) if caller else (0x157AE0, 3148)
    digest = "c8a9477cfde80e4f20aea99e8a5d61ab6bf519b02c1dddb98f48bf6c7b0357b4" if caller else SHA256
    regions = [
        ("callerFallbackWords", 0x1028EE4), ("callerFallbackControlWords", 0x1028F30),
        ("callerScalarGuardWords", 0x1028CA0), ("callerVectorGuardWords", 0x1028BE0),
        ("callerVectorTailWords", 0x1028C70), ("callerOuterAdvanceWords", 0x1028B64), ("callerRowSourceSetupWords", 0x1028B74), ("callerRowOutputSetupWords", 0x1028B84), ("callerRowMinimumWords", 0x1028B9C), ("callerWDispatchWords", 0x1028BA0), ("callerWSmallWords", 0x1028BAC), ("callerWVectorSetupWords", 0x1028BC0), ("callerScalarSetupWords", 0x1028C78), ("callerXAxisCenterWords", 0x1028A10), ("callerXDispatchWords", 0x1028A14), ("callerXSmallWords", 0x1028A1C), ("callerXVectorSetupWords", 0x1028A34), ("callerXIndexConstant", 0x1002530), ("callerXVectorWords", 0x1028A60), ("callerXVectorTailWords", 0x1028A88), ("callerXScalarPadWords", 0x1028A90), ("callerXScalarWords", 0x1028AA0), ("callerYSetupWords", 0x1028CD0), ("callerModeWords", 0x1028CE8), ("callerCallWords", 0x1028D28), ("callerReturnWords", 0x1028D40),
        ("callerFallbackSetupWords", 0x1028EB4)
    ] if caller else [
        ("standardScalarWords", 0x1581C0), ("standardVectorWords", 0x15838C),
        ("standardVectorExitWords", 0x158460), ("standardScalarEntryWords", 0x1581A8),
        ("standardRowConstantsWords", 0x158158), ("standardRowAliasWords", 0x158188),
        ("standardVectorEntryWords", 0x15835C), ("standardFloatSourceWords", 0x157EBC),
        ("standardFloatOutputWords", 0x15813C)
    ]
    if core:
        symbol = "_ZN2cv12cpu_baselineL14cvtScale16s32fEPKhmS2_mPhmNS_5Size_IiEEPv"
        address_size = (0x141560, 0x1E8)
        digest = "15e972173675ba589ae49ee8ac83355c8f8b8535ed05e945b8b9fdb6b0b7979e"
        regions = [("convertScalarWords", 0x141728), ("convertVectorWords", 0x1415D8), ("convertFunctionSetupWords", 0x14156C), ("convertRowEntryWords", 0x1415BC), ("convertVectorEntryWords", 0x1415CC), ("convertVectorStoreWords", 0x1415F8), ("convertVectorControlWords", 0x141600), ("convertScalarLoopWords", 0x141724)]
    data = elf.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 18)[0] != 183:
        raise ValueError("expected little-endian AArch64 ELF64")
    symbols = subprocess.check_output(["readelf", "-sW", str(elf)], text=True)
    entries = re.findall(rf"^\s*\d+:\s+([0-9a-f]+)\s+(\d+)\s+FUNC\s+.*\b{symbol}$", symbols, re.M)
    if not entries or any((int(a, 16), int(n)) != address_size for a, n in entries):
        raise ValueError("unexpected measured symbol address or size")
    words = pathlib.Path(__file__).with_name("CanonicalConvert.lean" if core else "CanonicalCallerELF.lean" if caller else "CanonicalELF.lean").read_text()
    phoff = struct.unpack_from("<Q", data, 32)[0]
    entsize, count = struct.unpack_from("<HH", data, 54)
    scalar_offset = None
    for name, address in regions:
        body = re.search(rf"def {name} .*? := \[(.*?)\]", words, re.S)
        expected = b"".join(struct.pack("<I", int(word, 16)) for word in re.findall(r"0x[0-9a-f]+", body[1]))
        for i in range(count):
            kind, flags, offset, vaddr, _, filesz = struct.unpack_from("<IIQQQQ", data, phoff + i * entsize)
            if kind == 1 and flags & (4 if name == "callerXIndexConstant" else 1) and vaddr <= address and address + len(expected) <= vaddr + filesz:
                start = offset + address - vaddr
                if name == regions[0][0]:
                    scalar_offset = start
                actual = data[start:start + len(expected)]
                if actual != expected:
                    mismatch = next(i for i, (a, b) in enumerate(zip(actual, expected)) if a != b)
                    raise ValueError(f"{name}: byte mismatch at 0x{address + mismatch:x}")
                break
        else:
            raise ValueError(f"{name}: no required file mapping")
        print(f"{name}: {len(expected)} bytes verified at 0x{address:x}")
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("measured OpenCV ELF SHA-256 mismatch")
    assert scalar_offset is not None
    return scalar_offset


if __name__ == "__main__":
    try:
        elf = pathlib.Path(sys.argv[1])
        caller = "--caller" in sys.argv[2:]
        core = "--core" in sys.argv[2:]
        offset = verify(elf, caller, core)
        if "--test-mutation" in sys.argv[2:]:
            data = bytearray(elf.read_bytes())
            mutation = 0x14172C if core else 0x1028F00 if caller else 0x158218
            base = 0x141728 if core else 0x1028EE4 if caller else 0x1581C0
            data[offset + mutation - base] ^= 1
            with tempfile.TemporaryDirectory(prefix="stereo-canonical-mutated-") as directory:
                mutated = pathlib.Path(directory) / "calib3d.so"
                mutated.write_bytes(data)
                try:
                    verify(mutated, caller, core)
                except ValueError as error:
                    if f"byte mismatch at 0x{mutation:x}" not in str(error):
                        raise
                    print(f"mutation rejected: {error}")
                else:
                    raise ValueError("mutated ELF unexpectedly accepted")
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
