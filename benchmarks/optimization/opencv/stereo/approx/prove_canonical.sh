#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
standard=${1:?usage: prove_canonical.sh /path/to/libopencv_calib3d.so /path/to/project.so /path/to/bench /path/to/libopencv_core.so}
specialized=${2:?usage: prove_canonical.sh /path/to/libopencv_calib3d.so /path/to/project.so /path/to/bench /path/to/libopencv_core.so}
caller=${3:?usage: prove_canonical.sh STANDARD_ELF SPECIALIZED_ELF CALLER_ELF CORE_ELF}
core=${4:?usage: prove_canonical.sh STANDARD_ELF SPECIALIZED_ELF CALLER_ELF CORE_ELF}
cache=$(mktemp -d "${TMPDIR:-/tmp}/stereo-canonical-proof.XXXXXXXX")
trap 'rm -rf "$cache"' EXIT
python3 "$here/verify_canonical_bytes.py" "$standard" --test-mutation
python3 "$here/verify_row_bytes.py" "$specialized" --test-mutation
python3 "$here/verify_canonical_bytes.py" "$caller" --caller --test-mutation
python3 "$here/verify_canonical_bytes.py" "$core" --core --test-mutation
export LEAN_PATH="$cache:${ROW_LEAN_PATH:-$root/lean/.lake/build/lib/lean}"
toolchain=$(cat "$root/lean/lean-toolchain")
for module in ProjectionBounds RowLanes RowBody RowStore RowVector RowScalar RowScalarStore RowScalarBlock \
    RowProgress RowLoops RowELF RowSetup RowABI CanonicalELF CanonicalMath CanonicalScalar \
    CanonicalMinimum CanonicalDot CanonicalFast CanonicalAxis CanonicalInput CanonicalPixel CanonicalFrame CanonicalScalarPost \
    CanonicalScalarMachine CanonicalScalarControl CanonicalRun CanonicalTransition CanonicalReferenceSetup CanonicalReferenceAlias CanonicalVectorLanes CanonicalVectorFrame \
    CanonicalVectorBody CanonicalVectorInput CanonicalVectorStore CanonicalVectorPost CanonicalVectorFinal CanonicalVectorDots CanonicalVectorPixel CanonicalVectorMachine \
    CanonicalVectorControl CanonicalVectorRun CanonicalFetched CanonicalReferenceVectorFetch CanonicalReferenceInit CanonicalReferenceControlFetch CanonicalReferenceDispatchFetch CanonicalReferenceFloatRow \
    CanonicalReferenceVectorSetup CanonicalReferenceVectorEntryFetch CanonicalCompose CanonicalReferenceScalarFetch CanonicalReferenceRowFetch CanonicalFastRun RowCallerLive CanonicalFastEntry CanonicalFastReturn \
    CanonicalFastFetch CanonicalFastSetupFetch CanonicalFastControlFetch CanonicalFastKernelFetch CanonicalCallerELF CanonicalCallerOuterAdvance CanonicalCallerRowGeometry CanonicalCallerModeMemory CanonicalCallerFallback \
    CanonicalCallerStore CanonicalCallerGuard CanonicalCallerRowMinimum CanonicalCallerWLanes CanonicalCallerWVectorArithmetic CanonicalCallerWVectorInterleave CanonicalCallerW CanonicalCallerWLoop \
    CanonicalCallerWVectorMem CanonicalCallerWVectorControl CanonicalCallerX CanonicalCallerXVector CanonicalCallerWVectorIteration CanonicalCallerWVectorLoop CanonicalCallerRowGeometryCompose CanonicalCallerRowGeometryFetch \
    CanonicalCallerXVectorControl CanonicalCallerXVectorLoop CanonicalCallerXVectorSetup CanonicalCallerWVectorSetup CanonicalCallerWSetup CanonicalCallerWCompose CanonicalCallerWDispatch CanonicalCallerGeometryWContract \
    CanonicalCallerWFetch CanonicalCallerCall CanonicalCallerYFetch CanonicalCallerMode CanonicalCallerModeFetch CanonicalCallerYCompose CanonicalCallerYReach CanonicalCallerReturn \
    CanonicalCallerYContract CanonicalCallerKernelFetch CanonicalCallerFallbackSetup CanonicalCallerXFetch CanonicalCallerWVectorFetch CanonicalCallerWDispatchFetch CanonicalCallerWSetupFetch CanonicalCallerWPreparationFetch \
    CanonicalCallerWLive CanonicalCallerWMemory CanonicalCallerWContract CanonicalCallerGeometryContract CanonicalCallerXCompose CanonicalCallerXDispatch CanonicalCallerMinBranch CanonicalCallerRangeBranch \
    CanonicalCallerReplace CanonicalConvert CanonicalConvertVector CanonicalConvertVectorMemory CanonicalConvertVectorControl CanonicalConvertScalarLoop CanonicalConvertVectorRun CanonicalConvertSetup \
    CanonicalCallerDispatch CanonicalCallerAdvance CanonicalCallerLoop CanonicalCallerTrace CanonicalCallerFallbackFetch CanonicalCallerPostReturnFetch CanonicalCallerSuffix CanonicalCallerWidth CanonicalCallerOuterLive CanonicalCallerYFallbackContract \
    CanonicalCallerWFallbackContract CanonicalCallerGeometryFallback CanonicalMeasuredBeforeY CanonicalMeasuredBeforeW CanonicalCallerRowFetch CanonicalCallerBeforeYFetch CanonicalRowExact CanonicalMeasuredRowFetch \
    CanonicalMeasuredBeforeYFetch CanonicalCallerBeforeWFetch CanonicalMeasuredBeforeWFetch CanonicalCallerBeforeGeometryFetch CanonicalMeasuredBeforeGeometryFetch CanonicalCallerGeometryLive; do
    lean "+$toolchain" -o "$cache/$module.olean" "$here/$module.lean"
done
