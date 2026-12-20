#!/usr/bin/env python3
"""Transfer original same-size machine-code windows into the rebuilt matcher.

Require the same offset within the same local function, exact old bytes and
surrounding context. Never scan for a short instruction pattern globally.
"""
import argparse
import hashlib
import pathlib
import subprocess
import sys

HERE=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import patch_stereo as patch

GROUPS={
    'bt': {'bounds','bt_shift','bt_loop'},
    'left': {'left_top'},
    'right': {'right'},
    'all': {'bounds','bt_shift','bt_loop','left_top','right'},
    'schedules': {'bounds','bt_control','left_schedule','right_schedule'},
    'bm': {'bm_short_a','bm_short_b'},
}


def symbols(path):
    result={}
    for line in subprocess.check_output(['llvm-nm','-n','-S','-C',str(path)],text=True).splitlines():
        parts=line.split(maxsplit=3)
        if len(parts)==4 and parts[2] in ('t','T'):
            address,size,_,name=parts
            result[name]=(int(address,16),int(size,16))
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument('original',type=pathlib.Path)
    p.add_argument('input',type=pathlib.Path)
    p.add_argument('output',type=pathlib.Path)
    p.add_argument('windows',type=pathlib.Path)
    p.add_argument('group',choices=GROUPS)
    a=p.parse_args()
    if a.input.resolve()==a.output.resolve(): raise ValueError('refuse overwrite')
    original=a.original.read_bytes()
    if hashlib.sha256(original).hexdigest()!=patch.BASE_SHA: raise ValueError('wrong pinned baseline')
    candidate=bytearray(a.input.read_bytes())
    old_symbols=symbols(a.original); new_symbols=symbols(a.input)
    a.windows.mkdir(parents=True,exist_ok=True)
    for name,start,end,transform in patch.make_windows():
        if name not in GROUPS[a.group]: continue
        # Select the smallest symbol containing the entire original window.
        matches=[(size,key,addr) for key,(addr,size) in old_symbols.items() if addr<=start and end<=addr+size]
        size,key,base=min(matches)
        new_base,new_size=new_symbols[key]
        new_start=new_base+start-base
        new_end=new_start+end-start
        if new_end>new_base+new_size: raise ValueError(f'{name}: outside target function')
        old_code=patch.extract(a.original,start,end)
        old=patch.assemble('\n'.join(old_code)+'\n',a.windows,name+'.orig')
        new=patch.assemble('\n'.join(transform(old_code.copy()))+'\n',a.windows,name+'.opt')
        off=patch.offset(original,start,len(old)); target=patch.offset(candidate,new_start,len(old))
        if len(old)!=end-start or len(new)!=len(old) or original[off:off+len(old)]!=old:
            raise ValueError(f'{name}: original assembly mismatch')
        # Use immutable input context, since windows can be adjacent.
        input_bytes=a.input.read_bytes()
        if input_bytes[target-16:target+len(old)+16]!=original[off-16:off+len(old)+16]:
            raise ValueError(f'{name}: original bytes/context mismatch at {new_start:#x}')
        candidate[target:target+len(new)]=new
        print(f'{name},{start:#x},{new_start:#x},{len(new)},{key}')
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_bytes(candidate);a.output.chmod(0o755)
    print('input',hashlib.sha256(a.input.read_bytes()).hexdigest())
    print('output',hashlib.sha256(candidate).hexdigest())

if __name__=='__main__': main()
