"""Patch the specific AArch64 musl build. Run in the experiment directory."""
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

build = Path(sys.argv[1])
original = bytearray((build/'a-rust').read_bytes())
if hashlib.sha256(original).hexdigest() != '21e028275e8b85753119e9a842897ab10dd96fff71855697ea8336904d50a1e6':
    raise ValueError('Unexpected rust binary. Recheck the offsets and register liveness.')

def assemble(name, tmp):
    obj = tmp / 'code.o'
    raw = tmp / 'code.bin'
    subprocess.run(['clang', '--target=aarch64-linux-musl', '-c', name+'.s',
                    '-o', obj], check=True)
    subprocess.run(['llvm-objcopy', '-O', 'binary', '-j', '.text', obj, raw], check=True)
    return raw.read_bytes()


with tempfile.TemporaryDirectory() as folder:
    tmp = Path(folder)
    patch = assemble('heap', tmp)
    proof = Path('Choose.lean').read_text()
    for name, side in [('before', 'L'), ('after', 'R')]:
        line = next(s for s in proof.splitlines() if s.startswith('def code'+side+' '))
        words = re.findall(r'0x([a-f0-9]+)#32', line)
        proved = b''.join(struct.pack('<I', int(w, 16)) for w in words)
        if assemble(name, tmp) != proved:
            raise ValueError(name+' differs from the Lean theorem')
    if len(patch) != 88 or patch[8:24] != proved[:-4]:
        raise ValueError('Patch size or proved selection instructions changed')
original[0x158a8:0x15900] = patch
if hashlib.sha256(original).hexdigest() != '3ef9b5c331658b475cef34a9b19f02baaeb4d4e45874a23b02d75fac0c352413':
    raise ValueError('Patched binary differs from the measured version')
(build/'patched').write_bytes(original)
(build/'patched').chmod(0o755)
