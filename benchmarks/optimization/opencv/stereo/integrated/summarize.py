#!/usr/bin/env python3
"""Median phase times and within-round speed ratios (same matcher reference)."""
import argparse
import csv
import pathlib
import statistics
import sys


def main():
    p=argparse.ArgumentParser()
    p.add_argument('timing',type=pathlib.Path)
    a=p.parse_args()
    rows=list(csv.DictReader(a.timing.open()))
    groups={}
    for row in rows:
        key=(int(row['D']),row['variant'])
        values=groups.setdefault(key,{})
        rep=int(row['round'])
        if rep in values: raise ValueError(f'duplicate trial {key} {rep}')
        values[rep]=row
    writer=csv.writer(sys.stdout)
    writer.writerow(['D','variant','repetitions','match_median_ms','projection_median_ms','total_median_ms','total_min_ms','total_max_ms',
                     'reference','reference_median_ms','ratio_of_medians','paired_ratio_min','paired_ratio_max','vs_sgbm_baseline_ratio'])
    median=statistics.median
    for (d,variant),group in sorted(groups.items()):
        ref='bm_baseline' if variant.startswith('bm_') else 'baseline'
        if (d,ref) not in groups: continue
        base=groups[d,ref]
        if set(group)!=set(base): raise ValueError(f'incomplete paired trials {d} {variant}')
        match=[float(r['match_ms']) for r in group.values()]
        project=[float(r['projection_ms']) for r in group.values()]
        total=[float(r['total_ms']) for r in group.values()]
        reference=[float(r['total_ms']) for r in base.values()]
        paired=[float(base[k]['total_ms'])/float(r['total_ms']) for k,r in group.items()]
        sgbm=groups.get((d,'baseline'))
        cross=median(float(r['total_ms']) for r in sgbm.values())/median(total) if sgbm else float('nan')
        fmt=lambda x:f'{x:.4f}'
        writer.writerow([d,variant,len(group),*map(fmt,[median(match),median(project),median(total),min(total),max(total)]),ref,
                         *map(fmt,[median(reference),median(reference)/median(total),min(paired),max(paired),cross])])

if __name__=='__main__': main()
