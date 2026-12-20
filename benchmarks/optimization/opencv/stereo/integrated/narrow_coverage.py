#!/usr/bin/env python3
"""Summarize exact path span eligibility and compare audited output bytes."""
import argparse
import csv
import filecmp
import pathlib
import re
import sys


def main():
    p=argparse.ArgumentParser()
    p.add_argument('audit',type=pathlib.Path)
    p.add_argument('reference',type=pathlib.Path)
    a=p.parse_args()
    stripes={};certificates={};d=None
    for line in (a.audit/'stderr.txt').read_text().splitlines():
        hdr=re.fullmatch(r'round=0 D=(\d+) variant=agg8_narrow_coverage',line)
        if hdr:
            d=int(hdr.group(1));stripes[d]={};certificates[d]={}
        elif line.startswith('agg8-reference-audit,'):
            fields=list(map(int,line.split(',')[1:]))
            if d is None or len(fields)!=10 or fields[0] in certificates[d]: raise ValueError(line)
            certificates[d][fields[0]]=fields[1:]
        elif line.startswith('narrow-coverage,'):
            fields=list(map(int,line.split(',')[1:]))
            if len(fields)!=5 or d is None or fields[0] in stripes[d]: raise ValueError(line)
            stripes[d][fields[0]]=fields[1:]
    writer=csv.writer(sys.stdout)
    writer.writerow(['D','candidate_pixels_with_overlap','left_eligible','top_eligible','right_eligible',
                     'left_fraction','top_fraction','right_fraction','overall_fraction','wide_fallback_fraction','output_equal','integer_winner_changes','certified','certified_fraction','wrong_certificates','raw_range_violations','cost_bound_violations','max_cost_error'])
    for d,rows in sorted(stripes.items()):
        if set(rows)!=set(range(4)): raise ValueError(f'D={d}: missing stripes')
        count,left,top,right=[sum(row[i] for row in rows.values()) for i in range(4)]
        if not count or any(x>count for x in [left,top,right]): raise ValueError(rows)
        fraction=(left+top+right)/(3*count)
        same=all(filecmp.cmp(a.audit/f'agg8_narrow_coverage-{d}.{ext}',a.reference/f'agg8_padded_plain_f32-{d}.{ext}',shallow=False) for ext in ['disp','xyz'])
        cert=certificates[d]
        if set(cert)!=set(rows): raise ValueError(f'D={d}: missing exact-reference audits')
        audited,certified,margin,span,bad_range,wrong,changes,violations=[sum(row[i] for row in cert.values()) for i in range(8)]
        maximum=max(row[8] for row in cert.values())
        if audited!=count or bad_range or wrong or violations: raise ValueError(f'D={d}: exact-reference audit failure')
        if not same: raise SystemExit(f'D={d}: audit output mismatch')
        writer.writerow([d,count,left,top,right,left/count,top/count,right/count,fraction,1-fraction,int(same),changes,certified,certified/count,wrong,bad_range,violations,maximum])
    if not stripes: raise SystemExit('no narrow coverage')


if __name__=='__main__': main()
