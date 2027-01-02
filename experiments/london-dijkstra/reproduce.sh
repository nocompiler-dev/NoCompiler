#!/usr/bin/env bash
# Measured sysroot: Debian arm64 musl-dev 1.2.5-3.1~deb13u1 with crtbeginT.o,
# crtend.o and libgcc*.a from libgcc-12-dev 12.2.0-14+deb12u1 in usr/lib/aarch64-linux-musl.
set -euo pipefail
: "${1:?usage: bash reproduce.sh /path/to/london-routing}"
: "${BLOOD_MUSL_SYSROOT:?set BLOOD_MUSL_SYSROOT to the arm64 musl sysroot}"
src=$(realpath "$1")
cd "$(dirname "$0")"
build="$PWD/build"
export CPU="${CPU:-3}"
unset PYTHONOPTIMIZE
mkdir -p "$build/project"

# The relative source path is part of the pinned Rust binary.
(cd "$src" && rustc --edition=2021 --target aarch64-unknown-linux-musl \
    -C linker=rust-lld -O src/main.rs -o "$build/a-rust")
cp "$src"/src/*.blood "$build/project/"
(cd "$build/project" && blood build --release --opt 3 --target aarch64-linux-musl -o "$build/a-blood")
python3 patch_quad.py "$build"
(cd "$build" && sha256sum -c ../native/SHA256SUMS)

for i in {1..10}; do
    RESULTS="$build/native-$i.csv" python3 bench.py "$src" "$build"
done
(cd "$build" && python3 ../compare.py "$src" "$build")

python3 - "$build" <<'PY'
import csv
import statistics
import sys
from pathlib import Path

samples = {}
for i in range(1, 11):
    with (Path(sys.argv[1]) / f"native-{i}.csv").open() as f:
        for row in csv.DictReader(f):
            key = (int(row["scene"]), row["binary"])
            samples.setdefault(key, []).append(int(row["ns"]))
for i, route in enumerate(["Trafalgar Square", "St Paul’s", "Westminster Bridge"], 1):
    rust, blood, quad = [statistics.median(samples[i, name]) / 1e6
                         for name in ("a-rust", "a-blood", "quad")]
    print(f"{route}: Rust {rust:.3f} ms, Blood {blood:.3f} ms, quad {quad:.3f} ms "
          f"({100 * (1 - quad / blood):.1f}% saved vs Blood)")
PY
