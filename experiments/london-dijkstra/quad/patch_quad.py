"""Apply only to the pinned original AArch64 Rust ELF. Requires GNU objcopy."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

build = Path(sys.argv[1])
elf = bytearray((build / 'a-rust').read_bytes())
if hashlib.sha256(elf).hexdigest() != '21e028275e8b85753119e9a842897ab10dd96fff71855697ea8336904d50a1e6':
    raise ValueError('Unexpected Rust binary')
# Store predecessor in the high word and distance in the low word.
# Initial distance is UINT32_MAX. Only strictly smaller distances can be stored.
changes = {
    0x225850: 'lsl x9,x24,#32',
    0x225860: 'str x9,[x21,x24,lsl #3]',
    0x225864: 'nop',
    0x225924: 'cmp x28,w8,uxtw',
    0x225948: 'ldur x8,[x29,#-96]',
    0x22595c: 'bfxil x8,x19,#0,#32',
    0x225a9c: 'ldr w8,[x1]',
    0x225ae4: 'add x12,x21,x23,lsl #3',
    0x225ae8: 'ldr w23,[x12,#4]',
    0x225b34: 'ldr w8,[x1]',
}

def assemble(src, tmp):
    obj, raw = tmp/'code.o', tmp/'code.bin'
    subprocess.run(['clang', '--target=aarch64-linux-musl', '-c', src, '-o', obj], check=True)
    subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', obj, raw], check=True)
    return raw.read_bytes()

with tempfile.TemporaryDirectory() as folder:
    tmp = Path(folder)
    single = tmp/'single.s'
    single.write_text('.text\n' + '\n'.join(changes.values()) + '\n')
    code = assemble(single, tmp)
    if len(code) != 4*len(changes):
        raise ValueError('Unexpected instruction count')
    for i, va in enumerate(changes):
        off = va - 0x210000
        elf[off:off+4] = code[4*i:4*i+4]
    code = assemble(Path(__file__).with_name('quad.s'), tmp)
    for start, end in [(0x22588c, 0x225900), (0x2259ac, 0x225a84)]:
        elf[start-0x210000:end-0x210000] = code[start-0x225870:end-0x225870]
if hashlib.sha256(elf).hexdigest() != '034548c4dbd34b6d8e5cef3f8ef3e3a1d9c42d2727936e256bc4f016fd0d6b1b':
    raise ValueError('Output differs from measured binary')
out = build/'quad'
out.write_bytes(elf)
out.chmod(0o755)
