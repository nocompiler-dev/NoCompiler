#!/usr/bin/env python3
"""Fail-closed benchmark runner: hash the requested ELF and verify dladdr identity."""
import argparse
import hashlib
import pathlib
import os
import subprocess
import sys

MARKER = 'NC_CALIB3D_LOADED='
MAPPED_MARKER = 'NC_CALIB3D_MAPPED='


def inode_identity(path):
    st = path.stat()
    return f'{os.major(st.st_dev)}:{os.minor(st.st_dev)}:{st.st_ino}'


def elf_identity(path):
    path = pathlib.Path(path).resolve(strict=True)
    if not path.is_file():
        raise ValueError(f'not a file: {path}')
    with path.open('rb') as stream:
        if stream.read(4) != b'\x7fELF':
            raise ValueError(f'not an ELF: {path}')
        stream.seek(0)
        sha = hashlib.sha256()
        for block in iter(lambda: stream.read(1024*1024), b''):
            sha.update(block)
        digest = sha.hexdigest()
    return path, digest


def requested_identity(expected, baseline=None):
    identity = elf_identity(expected)
    if baseline is not None:
        base = elf_identity(baseline)
        if identity[0] == base[0] or identity[1] == base[1]:
            raise ValueError(f'requested variant resolves to unmodified baseline: {expected}')
    return identity


def run_checked(command, expected, baseline=None, *, env=None, capture_stdout=False):
    path, digest = requested_identity(expected, baseline)
    inode = inode_identity(path)
    result = subprocess.run(command, env=env, text=True, stderr=subprocess.PIPE,
                            stdout=subprocess.PIPE if capture_stdout else None)
    if result.returncode:
        sys.stderr.write(result.stderr)
        result.check_returncode()
    reported = [line[len(MARKER):] for line in result.stderr.splitlines() if line.startswith(MARKER)]
    if len(reported) != 1:
        raise ValueError(f'expected one loaded calib3d identity, found {reported!r}')
    mapped = [line[len(MAPPED_MARKER):] for line in result.stderr.splitlines() if line.startswith(MAPPED_MARKER)]
    loaded, loaded_digest = elf_identity(reported[0])
    if mapped != [inode] or inode_identity(loaded) != inode:
        raise ValueError(f'loaded calib3d mapping/inode mismatch: {loaded} {loaded_digest} {mapped!r}; expected {path} {digest} {inode}')
    if (loaded, loaded_digest) != (path, digest):
        raise ValueError(f'loaded calib3d mismatch: {loaded} {loaded_digest}; expected {path} {digest}')
    result.loaded_path = str(loaded)
    result.loaded_sha256 = loaded_digest
    result.loaded_inode = inode
    result.stderr += f'NC_CALIB3D_SHA256={loaded_digest}\n'
    return result


def validate_projection_reports(stderr, expected_frames):
    reports=[]
    for line in stderr.splitlines():
        if not line.startswith('projection-check,'):
            continue
        record=dict(part.split('=',1) for part in line.split(',')[1:])
        reports.append(record)
    required={'admitted-errors','exact-errors','invalid-errors','nonfinite-errors','fallback-errors','block-errors'}
    if len(reports)!=expected_frames or len({r.get('frame') for r in reports})!=expected_frames:
        raise ValueError(f'missing or duplicate projection-check frame reports: expected {expected_frames}, got {len(reports)}')
    for report in reports:
        if not required.issubset(report) or any(int(report[k]) for k in required) or report.get('count-match')!='1':
            raise ValueError(f'projection-check failure: {report}')
        error=float(report['max-finite-error'])
        if not 0<=error<=0.0001:
            raise ValueError(f'projection-check finite error outside tolerance: {error}')
    return reports


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--expected', required=True, type=pathlib.Path)
    parser.add_argument('--baseline', type=pathlib.Path)
    parser.add_argument('--projection-frames', type=int)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command: parser.error('missing command')
    try:
        result = run_checked(command, args.expected, args.baseline,capture_stdout=True)
        if args.projection_frames is not None:
            validate_projection_reports(result.stderr,args.projection_frames)
        sys.stdout.write(result.stdout)
        sys.stderr.write(result.stderr)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'calib3d verification failed: {exc}\n')


if __name__ == '__main__':
    main()
