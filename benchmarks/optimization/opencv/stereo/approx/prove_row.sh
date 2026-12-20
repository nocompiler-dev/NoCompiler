#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
elf=${1:?usage: prove_row.sh /path/to/aarch64/project.so}
cache=$(mktemp -d "${TMPDIR:-/tmp}/stereo-row-proof.XXXXXXXX")
trap 'rm -rf "$cache"' EXIT
elf_hash=$(sha256sum -- "$elf")
printf 'row ELF SHA256: %s\n' "$elf_hash"
python3 "$here/verify_row_bytes.py" "$elf" --test-mutation
export LEAN_PATH="$cache:${ROW_LEAN_PATH:-$root/lean/.lake/build/lib/lean}"
toolchain=$(cat "$root/lean/lean-toolchain")
for module in ProjectionBounds RowLanes RowBody RowStore RowVector RowScalar RowScalarStore RowScalarBlock RowProgress RowLoops RowInvariant RowELF RowSetup RowCompose RowNegative; do
    printf 'Replay %s\n' "$module"
    lean "+$toolchain" -o "$cache/$module.olean" "$here/$module.lean"
done
if [[ $(sha256sum -- "$elf") != "$elf_hash" ]]; then
    echo "row ELF changed during proof replay" >&2
    exit 1
fi
echo "Decoded row proofs and negative controls passed."
