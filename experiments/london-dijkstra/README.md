# London Dijkstra on AArch64 Linux

The [Rust executable patch](patch_quad.py) uses a four-way heap and packs
distance and predecessor into one 64-bit record. Across 10,000 queries it
took **7.298 s**, saving **12.8% vs Blood** and **37.8% vs original Rust**.

## Native results

Qualcomm AArch64, WSL2, CPU 3, `trace=0`. The timer covers reset, search
and path reconstruction. [Route times](native/) are medians of 210 runs
each. The [batch total](native/blocks.csv) sums 40 blocks of 250 queries.

| Workload | Original Rust | Blood | Patched Rust | Time saved vs Blood |
|---|---:|---:|---:|---:|
| Trafalgar Square | 0.789 ms | 0.587 ms | 0.471 ms | 19.8% |
| St Paul’s | 0.616 ms | 0.499 ms | 0.422 ms | 15.5% |
| Westminster Bridge | 1.372 ms | 1.032 ms | 0.814 ms | 21.2% |
| 10,000 queries | 11.740 s | 8.372 s | 7.298 s | 12.8% |

All distances matched the reference. Paths and settled counts agreed
across implementations.

## Reproduce

From this directory, use [london-routing at c388f9e](https://github.com/bebuu-998/rust-vs-blood-dijkstra/tree/c388f9ee16b0214b636bcacf64ae5ed5f941d1c8/london-routing),
Rust 1.100.0 with `aarch64-unknown-linux-musl`, Blood 0.0.22, Clang 23,
GNU objcopy and Python 3. Set `BLOOD_MUSL_SYSROOT` as described in
[reproduce.sh](reproduce.sh). Results go to `build/`.

```sh
CPU=3 bash reproduce.sh /path/to/london-routing
python3 verify.py build/quad
```

The second command requires a built NoCompiler Lean checkout including
[Rel.Scratch](../../lean/NoCompiler/ISA/AArch64/Rel/Scratch.lean).

## Proof scope

[London.Query.final_equiv](QueryFinal.lean) proves conditional
`PartialEquivWithScratch` for one untraced query from 0x225850 through
the path and result stores, stopping before timing at 0x225b48.
Both finished runs agree on protected outputs and all memory outside
scratch. The caller must establish layout and safety conditions.
Machine-code termination and elapsed time are outside the proof.

Map data © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright)
via Geofabrik, adapted database under [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/).
