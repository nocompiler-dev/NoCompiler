#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
elf=${1:?usage: prove_row.sh /path/to/aarch64/project.so}
cache=$(mktemp -d "${TMPDIR:-/tmp}/stereo-row-proof.XXXXXXXX")
trap 'rm -rf "$cache"' EXIT
python3 "$here/verify_row_bytes.py" "$elf" --test-mutation
export LEAN_PATH="$cache:${ROW_LEAN_PATH:-$root/lean/.lake/build/lib/lean}"
toolchain=$(cat "$root/lean/lean-toolchain")
for module in ProjectionBounds RowLanes RowBody RowStore RowVector RowScalar RowScalarStore RowScalarBlock RowProgress RowLoops RowInvariant RowELF RowSetup RowCompose RowNegative; do
    lean "+$toolchain" -o "$cache/$module.olean" "$here/$module.lean"
done
