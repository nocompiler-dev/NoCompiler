#!/usr/bin/env python3
"""Check the machine-code slices used by BMSadSlice.lean against actual ELFs."""
import argparse
from pathlib import Path
import hashlib
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from patch_stereo import offset


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('original', type=Path)
    parser.add_argument('patched', type=Path)
    args = parser.parse_args()
    lean = Path(__file__).with_name('BMSadSlice.lean').read_text()
    for name, path in [('original', args.original), ('patched', args.patched)]:
        data = path.read_bytes()
        arithmetic = re.search(rf'def {name}Arithmetic .*? := #\[(.*?)\]', lean, re.S)
        suffixes = re.search(rf'def {name} \(second .*?\n(?=def )', lean, re.S)
        if not arithmetic or not suffixes:
            raise SystemExit(f'missing Lean code arrays: {name}')
        words = re.findall(r'(0x[0-9a-f]+)#32', arithmetic[1])
        for address, suffix in re.findall(r'⟨(0x[0-9a-f]+)#64, \w+Arithmetic \+\+ #\[(.*?)\]⟩', suffixes[0], re.S):
            all_words = words + re.findall(r'(0x[0-9a-f]+)#32', suffix)
            raw = struct.pack('<' + 'I'*len(all_words), *(int(w, 16) for w in all_words))
            addr = int(address, 16)
            off = offset(data, addr, len(raw))
            if data[off:off+len(raw)] != raw:
                raise SystemExit(f'{name} ELF byte mismatch at {address}')
            print(f'{name} {address}: {len(words)} proved arithmetic words, {len(all_words)} audited suffix words')
        if len(re.findall(r'⟨(0x[0-9a-f]+)#64, \w+Arithmetic \+\+ #\[(.*?)\]⟩', suffixes[0], re.S)) != 2:
            raise SystemExit(f'expected two clones: {name}')
        print(f'{name} SHA256 {hashlib.sha256(data).hexdigest()}')


if __name__ == '__main__':
    main()
