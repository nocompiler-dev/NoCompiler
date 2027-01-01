# London Dijkstra on AArch64 Linux

The [four-way heap patch](quad/patch_quad.py) reduced elapsed time by
**12.7% versus Blood** and **39.0% versus unmodified Rust** over the
10,000 London queries. It replaces the binary heap and packs distance and
predecessor into one 64-bit node record in the Rust executable.

## Native results

We ran the AArch64 Linux binaries directly on Qualcomm hardware under
WSL2, pinned to logical CPU 3. All timed samples used `trace=0`. This
disables per-node timestamps while keeping the program's elapsed timer
for reset, search and path reconstruction.

### Individual routes

Each cell is the median in milliseconds across 210 runs per binary and
route (10 sets of 21). Each set warmed up each binary once, then rotated
the route and executable order. The binary-heap column is the earlier
88-byte Rust patch. Unmodified Rust supplied the reference output in
this test. Its timing is included in the batch below.

| Destination | Binary-heap patch | Blood | Four-way patch | Time saved vs Blood |
|---|---:|---:|---:|---:|
| Trafalgar Square | 0.488 | 0.446 | 0.365 | 18.2% |
| St Paul’s | 0.375 | 0.361 | 0.280 | 22.5% |
| Westminster Bridge | 0.751 | 0.702 | 0.591 | 15.8% |

[Route samples](quad/native/) record nanoseconds. Percentages use
unrounded medians. A separate traced Rust run verified the upstream
signatures. Each measured run matched its distance, complete path and
settled count.

### All 10,000 queries

| Executable | Total elapsed time |
|---|---:|
| Rust (`a-rust`) | 8.313 s |
| Binary-heap patch (`patched`) | 6.031 s |
| Blood (`a-blood`) | 5.802 s |
| Four-way patch (`quad`) | **5.068 s** |

The [batch measurements](quad/native/blocks.csv) cover 40 blocks of 250
queries, rotating the four executables. Totals sum each block's final
cumulative timer. Every distance matched `reference-mm.txt` and all
non-time output words agreed across all four binaries.

## Proof scope

[London.Query.final_equiv](quad/QueryFinal.lean) proves conditional
partial equivalence between the original Rust and four-way AArch64 code
for one trace-disabled query. The region starts after allocation and
reset at 0x225850 and ends after path and result stores at 0x225b48,
before the elapsed-time call. The caller must establish the memory
layout and safety conditions. See the [proof and replay instructions](quad/README.md).

## Reproduce the native measurements

Run from this directory on AArch64 Linux with Python 3 assertions enabled.
Use a separate checkout of [upstream at c388f9e](https://github.com/bebuu-998/rust-vs-blood-dijkstra/tree/c388f9ee16b0214b636bcacf64ae5ed5f941d1c8).
Set `src` to its absolute `london-routing` path. The measured builds used
Rust 1.100.0 (0ef1bc386), Blood 0.0.22 and Clang 23 for Blood.
`BLOOD_MUSL_SYSROOT` pointed to Debian arm64 musl-dev 1.2.5-3.1~deb13u1
with crtbeginT.o, crtend.o and libgcc*.a from libgcc-12-dev
12.2.0-14+deb12u1 in usr/lib/aarch64-linux-musl. Patching needs Clang
and GNU objcopy. Use the relative Rust source path shown to reproduce
the pinned binary hash.

```sh
set -e
src=$(realpath ../../../rust-vs-blood-dijkstra/london-routing)
build="$PWD/build"
mkdir -p "$build/project"
rustup target add aarch64-unknown-linux-musl
(cd "$src" && rustc --edition=2021 --target aarch64-unknown-linux-musl \
  -C linker=rust-lld -O src/main.rs -o "$build/a-rust")
cp "$src"/src/*.blood "$build/project/"
(cd "$build/project" && blood build --release --opt 3 --target aarch64-linux-musl -o "$build/a-blood")
python3 quad/patch_quad.py "$build"
```

The original measurement order includes the binary-heap baseline.
Rebuild it from Git history with `llvm-objcopy` on PATH. Check all
four hashes before measuring. The commands write new CSVs under
`build/` and preserve the published samples.

```sh
mkdir -p "$build/baseline"
git -C ../.. archive 5017ea5d1:experiments/london-dijkstra \
  Choose.lean before.s after.s heap.s patch.py | tar -x -C "$build/baseline"
(cd "$build/baseline" && python3 patch.py "$build")
sums="$PWD/quad/native/SHA256SUMS"
(cd "$build" && sha256sum -c "$sums")
export CPU=3
for i in $(seq 1 10); do
  RESULTS="$build/native-$i.csv" python3 quad/bench.py "$src" "$build"
done
compare="$PWD/quad/compare.py"
(cd "$build" && python3 "$compare" "$src" "$build")
```

Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright)
via Geofabrik, adapted database under [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/).
See upstream data/meta.json for the snapshot.
