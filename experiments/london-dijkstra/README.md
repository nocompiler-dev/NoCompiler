# London Dijkstra on AArch64 Linux

The archive contains three static musl binaries and the inputs. On AArch64 Linux,
run these commands from the extracted directory with Python 3.

```sh
sha256sum -c SHA256SUMS
python3 bench.py london-routing bin
python3 check_batch.py london-routing bin
```

Set CPU to an available logical CPU to override the first allowed CPU.
Set RUNNER=qemu-aarch64-static for emulation. The benchmark writes results.csv.
Run Python with assertions enabled. The batch check is separate from timing.

## QEMU user mode

QEMU 11.0.0 on AMD EPYC 9R14, CPU 3. Medians in milliseconds from qemu.csv.
Each executable gets one warm-up and 21 separate processes per route. Route order
and the first executable rotate. The timer in each program includes reset,
search, per-node timestamps and reconstruction. No bubblewrap. QEMU translates
instructions and handles guest clock calls on the host. These times do not
predict native speedups.

| Target | Rust | Blood | Patched Rust | Time saved vs Blood |
|---|---:|---:|---:|---:|
| Trafalgar Square | 4.653 | 4.489 | 3.977 | 11.4% |
| St Paul’s | 3.775 | 3.782 | 3.416 | 9.7% |
| Westminster Bridge | 7.549 | 7.888 | 6.729 | 14.7% |

bench.py compares distance, path, settlement count and ordered parent/node
pairs against the published signatures. It checks monotonic timestamps.
check_batch.py compares every distance against reference-mm.txt and all
non-time output words across executables on the 10,000 untraced queries.

## Binary rewrite and proof boundary

heap.s replaces 88 bytes at file offset 0x158a8 (VA 0x2258a8) in a-rust.
The original heap pop checks old size against allocation length before loading
tail. Inside the loop the left child is at most the new size. Its neighbor
is at most the old size. LDP reads both, and CSEL picks the smaller unsigned
packed key with ties going left. If the right child is absent its slot still
holds tail. Selecting tail stops the sift immediately. Earlier stores only
touched ancestors. The outer size check and final store check remain.

## Whole-loop proof

Region.lean uses NoCompiler's AArch64 Step, Exec and Rel.Run with Perm.top
and the Arm64 memory permission checks. It covers [0x2258a8, 0x225900).
Run the following from the extracted archive with a built NoCompiler checkout
at cdf045717fe90c4e3870db98e3910e66f8500314. For a source checkout of this
experiment, substitute the directory containing the measured binaries for bin.

```sh
python3 verify_region.py bin /path/to/NoCompiler
```

The script locates the executable ELF segments, compares both 88-byte regions
with the Lean code images, checks the benchmark hashes, runs Lean and checks
the axiom reports. The ELF comparison is an external check. Lean decodes the
concrete words at their original PCs. Both theorems use only propext,
Classical.choice and Quot.sound.

* Entry assumes a running state at the loop head. With j=x11 and n=x21,
  1 ≤ j ≤ n < 2^60, x12=2j ≤ n, n+1 < x26. The heap at x22 is readable
  at indices 0 through n+1, writable through n, and slot n+1 contains x9.
  Keys are arbitrary 64-bit words. The proof needs no heap ordering assumption.
* London.region_total proves that all executions on both sides reach the
  continuation without fault. Each store preserves the tail slot and required
  access rights. The measure n-j decreases on every back edge.
* London.region_equiv compares all finished runs from that common state.
  Both reach 0x225900 running, with identical memory, SP, vector registers
  and general registers except x13 and x14. In particular x10 is the same
  insertion index. NZCV and the two temporary registers may differ.
* The surrounding code supplies the entry conditions and treats these temporary
  values as dead. Those caller obligations and the rest of the ELF are outside
  the theorem. The first instruction at 0x225900 overwrites NZCV.

Choose.lean and Step.lean are earlier standalone checks of child selection and
arithmetic. The region proof is independent of both.

## Rebuild from the experiment directory

Use [upstream](https://github.com/bebuu-998/rust-vs-blood-dijkstra/tree/c388f9ee16b0214b636bcacf64ae5ed5f941d1c8)
as a separate checkout. Rust 1.100.0 (0ef1bc386), Blood 0.0.22, Clang 23
for Blood, Clang 15 and llvm-objcopy for patching. BLOOD_MUSL_SYSROOT pointed
to Debian arm64 musl-dev 1.2.5-3.1~deb13u1 with crtbeginT.o, crtend.o and
libgcc*.a from libgcc-12-dev 12.2.0-14+deb12u1 in usr/lib/aarch64-linux-musl.

```sh
src=../../../rust-vs-blood-dijkstra/london-routing
mkdir -p build/project
rustup target add aarch64-unknown-linux-musl
rustc --edition=2021 --target aarch64-unknown-linux-musl -C linker=rust-lld -O "$src/src/main.rs" -o build/a-rust
cp "$src"/src/*.blood build/project/
(cd build/project && blood build --release --opt 3 --target aarch64-linux-musl -o "$PWD/../a-blood")
python3 patch.py build
CPU=3 RUNNER=qemu-aarch64-static python3 bench.py "$src" build
```

The patch refuses other binary hashes because offsets and live registers
can change with the toolchain. Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright)
via Geofabrik, adapted database under [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/).
See data/meta.json for the snapshot.
