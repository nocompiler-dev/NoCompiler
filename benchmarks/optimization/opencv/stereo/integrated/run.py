#!/usr/bin/env python3
"""Interleaved single-frame timed trials, with one untimed warmup per process."""
import argparse
import csv
import filecmp
import os
import pathlib
import random
import subprocess
import sys
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent.parent))
from loaded_calib3d import requested_identity, run_checked, validate_projection_reports

# name: (library directory, subpixel, aggregation, projection, matcher)
VARIANTS={
    'baseline': ('baseline',0,0,'cv','sgbm'),
    'bt': ('bt',0,0,'cv','sgbm'),
    'left': ('left',0,0,'cv','sgbm'),
    'right': ('right',0,0,'cv','sgbm'),
    'schedules': ('schedules',0,0,'cv','sgbm'),
    'patches': ('all',0,0,'cv','sgbm'),
    'disabled': ('experimental',0,0,'cv','sgbm'),
    'bucket': ('experimental',1,0,'cv','sgbm'),
    'fp32': ('baseline',0,0,'f32','sgbm'),
    'patches_bucket': ('combined',1,0,'cv','sgbm'),
    'cumulative': ('combined',1,0,'f32','sgbm'),
    'agg8': ('experimental',0,1,'cv','sgbm'),
    'agg8_cumulative': ('combined',1,1,'f32','sgbm'),
    'bm_baseline': ('baseline',0,0,'cv','bm'),
    'bm_patch': ('bm',0,0,'cv','bm'),
    'bm_cumulative': ('bm',0,0,'f32','bm'),
}

PRIMARY_VARIANTS=list(VARIANTS)
VARIANTS.update({
    'agg8_padded': ('padded',0,1,'cv','sgbm'),
    'bucket_fp32': ('experimental',1,0,'f32','sgbm'),
    'specialized64': ('baseline',0,0,'f64','sgbm'),
    'schedules_fp32': ('schedules',0,0,'f32','sgbm'),
    'schedules_bucket_fp32': ('experimental-schedules',1,0,'f32','sgbm'),
    'agg8_padded_f32': ('padded',1,1,'f32','sgbm'),
    'agg8_padded_plain_f32': ('padded',0,1,'f32','sgbm'),
    'agg8_fused_plain_f32': ('fused',0,1,'f32','sgbm'),
    'agg8_fused_branchfree': ('fused-branchfree',0,1,'f32','sgbm'),
    'agg8_narrow_coverage': ('narrow-coverage',0,1,'f32','sgbm'),
    'agg8_reference_audit': ('audit-reference',1,1,'f32','sgbm'),
    'agg8_padded_cumulative': ('padded-combined',1,1,'f32','sgbm'),
})

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=pathlib.Path,required=True)
    p.add_argument('--sysroot',type=pathlib.Path,required=True)
    p.add_argument('--output',type=pathlib.Path,required=True)
    p.add_argument('--rounds',type=int,default=2)
    p.add_argument('--variants',nargs='+',choices=VARIANTS,default=PRIMARY_VARIANTS)
    p.add_argument('--disparities',type=int,nargs='+',default=[64,128,256])
    p.add_argument('--width',type=int,default=2592)
    p.add_argument('--height',type=int,default=1944)
    p.add_argument('--scene',choices=['slant','shift','raw'],default='slant')
    p.add_argument('--raw',nargs=2,type=pathlib.Path)
    p.add_argument('--warmups',type=int,default=1)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--timing-only',action='store_true', help='allow an isolated variant without reference comparison; projection and repeated byte checks still run')
    a=p.parse_args()
    if a.scene=='raw' and not a.raw: p.error('raw requires two paths')
    root=a.work.resolve(); out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    base=root/'aarch64/lib'; integrated=root/'integrated'
    fields=['round','order','scene','width','height','D','variant','match_ms','projection_ms','total_ms','fallback_pixels','disp_hash','xyz_hash','loaded_calib3d_path','loaded_calib3d_sha256','loaded_calib3d_inode']
    for name in a.variants:
        library=VARIANTS[name][0]
        expected=(base if library=='baseline' else integrated/library)/'libopencv_calib3d.so.412'
        requested_identity(expected, None if library=='baseline' else base/'libopencv_calib3d.so.412')
    if not a.timing_only and set(a.variants) not in ({'agg8_reference_audit'},{'agg8_narrow_coverage'}):
        if any(not name.startswith('bm_') for name in a.variants) and 'baseline' not in a.variants:
            p.error('reference comparison requires baseline in the matrix')
        if any(name.startswith('bm_') for name in a.variants) and 'bm_baseline' not in a.variants:
            p.error('BM reference comparison requires bm_baseline in the matrix')
    rng=random.Random(123)
    with (out/'timing.csv').open('w',newline='') as stream, (out/'stderr.txt').open('w') as err:
        writer=csv.writer(stream);writer.writerow(fields);stream.flush()
        orders={d:rng.sample(a.variants,len(a.variants)) for d in a.disparities}
        for repetition in range(a.rounds):
            disparities=a.disparities if repetition%2==0 else list(reversed(a.disparities))
            for d in disparities:
                order=orders[d] if repetition%2==0 else list(reversed(orders[d]))
                # Rotate every pair of rounds for longer runs.
                rotation=(repetition//2)%len(order)
                order=order[rotation:]+order[:rotation]
                for index,name in enumerate(order):
                    library,bucket,agg,project,matcher=VARIANTS[name]
                    lib=base if library=='baseline' else integrated/library
                    env={'LD_LIBRARY_PATH':f'{lib}:{base}', 'NC_STEREO_SUBPIXEL_BUCKET':str(bucket),
                         'NC_STEREO_AGG8':str(agg),'NC_STEREO_WARMUPS':str(a.warmups)}
                    canonical=out/f'{name}-{d}'
                    prefix=canonical if repetition==0 else out/f'.verify-{name}-{d}-{repetition}'
                    env['STEREO_APPROX_DUMP']=str(prefix)
                    if a.audit: env['NC_STEREO_AGG8_AUDIT']='1'
                    # Start each trial with a clean set of opt-in environment switches.
                    hostenv=os.environ.copy()
                    for key in [*env,'STEREO_APPROX_DUMP','NC_STEREO_AGG8_AUDIT']:
                        hostenv.pop(key,None)
                    cmd=['qemu-aarch64-static','-L',str(a.sysroot)]
                    for key,value in env.items(): cmd+=['-E',f'{key}={value}']
                    cmd += [str(integrated/'aarch64/pipeline'),str(a.width),str(a.height),str(d),'4','123',a.scene,matcher,project]
                    if a.raw: cmd+=list(map(str,a.raw))
                    result=run_checked(cmd,lib/'libopencv_calib3d.so.412',
                                       None if library=='baseline' else base/'libopencv_calib3d.so.412',
                                       env=hostenv,capture_stdout=True)
                    if a.audit and name in {'agg8_reference_audit','agg8_narrow_coverage'}:
                        audit_rows=[list(map(int,line.split(',')[1:])) for line in result.stderr.splitlines() if line.startswith('agg8-reference-audit,')]
                        if len(audit_rows)!=4*(a.warmups+1) or any(len(row)!=10 or row[5] or row[6] or row[8] for row in audit_rows):
                            raise ValueError(f'exact-reference aggregation audit failed: {name} D={d}: {audit_rows}')
                    if project in ('f32','f64'):
                        validate_projection_reports(result.stderr,a.warmups+1)
                    if repetition!=0:
                        for suffix in ('.disp','.xyz'):
                            actual=pathlib.Path(str(prefix)+suffix)
                            if not filecmp.cmp(str(canonical)+suffix,actual,shallow=False):
                                raise ValueError(f'frame output differs: {name} D={d} round={repetition} {suffix}')
                            actual.unlink()
                    row=[repetition,index,a.scene,a.width,a.height,d,name,*result.stdout.strip().split(','),result.loaded_path,result.loaded_sha256,result.loaded_inode]
                    if len(row)!=len(fields): raise ValueError(result.stdout)
                    writer.writerow(row);stream.flush()
                    err.write(f'round={repetition} D={d} variant={name}\n{result.stderr}');err.flush()
                    print(','.join(map(str,row)),flush=True)
    # Correctness comparisons are a separate native process, after all measured
    # phases. An audit-only run is checked with audit_results.py against primary.
    if not a.timing_only and set(a.variants) not in ({'agg8_reference_audit'},{'agg8_narrow_coverage'}):
        subprocess.run([sys.executable,str(pathlib.Path(__file__).with_name('accuracy.py')),str(out)],check=True)
    elif a.timing_only:
        print('timing-only: cross-matcher reference comparison explicitly skipped',file=sys.stderr)

if __name__=='__main__': main()
