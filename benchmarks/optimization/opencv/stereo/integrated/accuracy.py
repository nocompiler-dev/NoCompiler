#!/usr/bin/env python3
"""Compare every first-trial output with its unmodified matcher reference."""
import argparse
import csv
import filecmp
import pathlib
import subprocess
import tempfile

HERE=pathlib.Path(__file__).resolve().parent


def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=pathlib.Path)
    p.add_argument('--allow-incomplete',action='store_true')
    a=p.parse_args()
    rows=list(csv.DictReader((a.directory/'timing.csv').open()))
    counts={}
    for row in rows:
        key=(row['variant'],row['D'])
        hashes=(row['disp_hash'],row['xyz_hash'])
        if key in counts and counts[key]!=hashes: raise SystemExit(f'nondeterministic output: {key}')
        counts[key]=hashes
    for (variant,d),hashes in counts.items():
        if variant in {'agg8_padded_f32','agg8_padded_cumulative'} and ('agg8_cumulative',d) in counts:
            if hashes!=counts['agg8_cumulative',d]: raise SystemExit(f'{variant} D={d}: padded/compact output differs')
    for (variant,d),hashes in counts.items():
        if variant in {'agg8_fused_plain_f32','agg8_fused_branchfree'} and ('agg8_padded_plain_f32',d) in counts:
            if hashes!=counts['agg8_padded_plain_f32',d]: raise SystemExit(f'fused/padded byte output differs at D={d}')
            for suffix in ('.disp','.xyz'):
                if not filecmp.cmp(a.directory/f'{variant}-{d}{suffix}',a.directory/f'agg8_padded_plain_f32-{d}{suffix}',shallow=False):
                    raise SystemExit(f'fused/padded output bytes differ at D={d}: {suffix}')
    keys=['pixels','valid_baseline','valid_candidate','invalid_mismatch','changed_disparities','nonfinite_class_mismatch',
          'truth_interior','truth_valid_baseline','truth_valid_candidate','truth_bad1_baseline','truth_bad1_candidate',
          'invalidated','newly_valid','disparity_bad1']
    keys += [f'{metric}_{stat}' for metric in ['disparity_px','xyz','depth','all_finite_xyz','truth_baseline_px','truth_candidate_px','depth_ge1','depth_ge10','depth_ge50']
             for stat in ['count','mae','p99','max']]
    with tempfile.TemporaryDirectory() as tmp:
        exe=pathlib.Path(tmp)/'compare'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'compare.cpp'),'-o',str(exe)],check=True)
        with (a.directory/'accuracy.csv').open('w',newline='') as out:
            writer=csv.writer(out);writer.writerow(['D','variant','reference',*keys])
            for row in rows:
                if row['round']!='0': continue
                d,v=row['D'],row['variant']
                reference='bm_baseline' if v.startswith('bm_') else 'baseline'
                refs=[reference]
                if v=='bm_baseline' and ('baseline',d) in counts: refs.append('baseline')
                for ref in refs:
                    path=a.directory/f'{ref}-{d}'
                    candidate=a.directory/f'{v}-{d}'
                    if a.allow_incomplete and not pathlib.Path(str(path)+'.xyz').exists(): continue
                    result=subprocess.check_output([str(exe),str(path),str(candidate),row['width'],row['height'],d,row['scene']],text=True)
                    values=result.strip().split(',')
                    if len(values)!=len(keys): raise ValueError(result)
                    metrics=dict(zip(keys,values))
                    if ref==reference:
                        exact={'baseline','bt','left','right','schedules','patches','disabled','bm_baseline','bm_patch'}
                        projection_only={'fp32','bm_cumulative','schedules_fp32','specialized64'}
                        bucket={'bucket','patches_bucket','cumulative','bucket_fp32','schedules_bucket_fp32'}
                        if v in exact|projection_only and not filecmp.cmp(str(path)+'.disp',str(candidate)+'.disp',shallow=False):
                            raise SystemExit(f'{v} D={d}: disparity bytes differ')
                        if v in exact and not filecmp.cmp(str(path)+'.xyz',str(candidate)+'.xyz',shallow=False):
                            raise SystemExit(f'{v} D={d}: XYZ bytes differ')
                        if v=='specialized64' and float(metrics['all_finite_xyz_max'])!=0:
                            raise SystemExit(f'{v} D={d}: exact specialization differs')
                        if v in projection_only and (int(metrics['nonfinite_class_mismatch']) or int(metrics['invalid_mismatch']) or float(metrics['all_finite_xyz_max'])>0.0001):
                            raise SystemExit(f'{v} D={d}: projection exceeds contract')
                        if v in bucket and (int(metrics['invalid_mismatch']) or int(metrics['nonfinite_class_mismatch']) or float(metrics['disparity_px_max'])>0.25):
                            raise SystemExit(f'{v} D={d}: bucket exceeds contract')
                    writer.writerow([d,v,ref,*values]);out.flush()
                    print(d,v,ref,result.strip(),flush=True)

if __name__=='__main__': main()
