# Verified memory disambiguation on CVA6

The design, the assumptions and the hardware rule are in
[docs/typed/mem-disambig.md](../../docs/typed/mem-disambig.md).

| path | what |
|------|------|
| `kernels/kernels.c` | the five kernels; `fir.s`, `matmul.s`: their checked annotations, written by hand |
| `bench/` | the bare-metal driver linked with the checked object |
| `cva6/cva6-vmd.patch`, `cva6/rtl/vmd_table.sv` | the CVA6 change, against `cva6/cva6.commit` |
| `cva6/tb/` | the Verilator testbench (behavioral AXI memory) |
| `cva6/build.sh` | builds the model (`CVA6_DIR`, `VERILATOR`, `OUT`) |
| `tools/vmd.py` | ELF to hex, the region table, the byte comparison |
| `run.sh` | check, export, link, simulate, compare |

Setup used: Verilator 5.032 built from source, clang 15 and ld.lld for the RV64 program, a CVA6
checkout with the `hpdcache` and `cvfpu` submodules (shallow) and
`verif/patches/hpdcache-bufferable-attribute.patch` applied to hpdcache.
