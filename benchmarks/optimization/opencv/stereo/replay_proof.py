#!/usr/bin/env python3
"""Replay a NoCompiler proof and require a positive, correctly ELF-bound receipt."""
import argparse
import json
import pathlib
import subprocess
import sys
from loaded_calib3d import elf_identity


def validate_receipt(receipt, status, command):
    if receipt.get('status') != status or receipt.get('verdict') != 'accept':
        raise ValueError(f'expected {status}/accept, got {receipt.get("status")}/{receipt.get("verdict")}')
    if receipt.get('scope') != ('region' if status=='region-proved' else 'function'):
        raise ValueError('receipt proof scope mismatch')
    if not receipt.get('theorem') or not receipt.get('audited_module'):
        raise ValueError('receipt lacks checked theorem identity')
    if receipt.get('run',{}).get('exit_code') != 0:
        raise ValueError('receipt does not record successful replay')
    pos=command.index('prove')
    left,right=command[pos+1:pos+3]
    binding=receipt.get('elf_binding',{})
    for key,operand in [('left',left),('right',right)]:
        # Region receipts name the entry, omitting the CLI's explicit end.
        expected=operand.rsplit(':',1)[0] if status=='region-proved' and operand.count(':')>=2 else operand
        if receipt.get(key)!=expected:
            raise ValueError(f'{key} receipt operand mismatch')
        image=operand.split(':',1)[0]
        if binding.get(key)!=elf_identity(image)[1]:
            raise ValueError(f'{key} receipt ELF hash mismatch')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--receipt',type=pathlib.Path,required=True)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--status',choices=['proved','region-proved'])
    mode.add_argument('--optional',action='store_true')
    parser.add_argument('command',nargs=argparse.REMAINDER)
    args=parser.parse_args()
    command=args.command[1:] if args.command[:1]==['--'] else args.command
    if not command: parser.error('missing proof command')
    args.receipt.parent.mkdir(parents=True,exist_ok=True)
    # Truncate before launch, so an old positive receipt never survives failure.
    args.receipt.write_text('')
    try:
        result=subprocess.run(command,text=True,stdout=subprocess.PIPE)
        args.receipt.write_text(result.stdout)
        receipt=json.loads(result.stdout)
        if args.optional:
            print(f'optional proof attempt {args.receipt.name}: exit {result.returncode}, {receipt.get("status")}/{receipt.get("verdict")}',file=sys.stderr)
            return
        result.check_returncode()
        validate_receipt(receipt,args.status,command)
    except (OSError,ValueError,KeyError,TypeError,AttributeError,subprocess.CalledProcessError) as exc:
        if args.optional:
            print(f'optional proof attempt {args.receipt.name} failed explicitly: {exc}',file=sys.stderr)
            return
        parser.exit(1,f'proof replay failed: {args.receipt}: {exc}\n')


if __name__=='__main__': main()
