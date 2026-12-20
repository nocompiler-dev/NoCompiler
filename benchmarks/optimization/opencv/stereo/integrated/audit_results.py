#!/usr/bin/env python3
"""Aggregate untimed exact-reference stripe audits and check timed output identity."""
import argparse
import csv
import filecmp
import pathlib
import re
import sys


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('audit',type=pathlib.Path)
    parser.add_argument('primary',type=pathlib.Path)
    args=parser.parse_args()
    stripes={}
    d=None
    for line in (args.audit/'stderr.txt').read_text().splitlines():
        header=re.fullmatch(r'round=0 D=(\d+) variant=agg8_reference_audit',line)
        if header:
            d=int(header.group(1))
            stripes[d]={}
        elif line.startswith('agg8-reference-audit,'):
            fields=list(map(int,line.split(',')[1:]))
            stripe=fields[0]
            if d is None or len(fields)!=10 or stripe in stripes[d]: raise ValueError(line)
            stripes[d][stripe]=fields[1:]
    writer=csv.writer(sys.stdout)
    writer.writerow(['D','processed_with_overlap','certified','certified_fraction','coarse_margin_certified','spread_certified',
                     'uncertain','range_violations','wrong_certificates','integer_winner_changes','cost_bound_violations','max_cost_error','output_bytes_equal'])
    for d,rows in sorted(stripes.items()):
        if set(rows)!=set(range(4)): raise ValueError(f'D={d} missing stripes')
        # Each row: audited, certified, margin, span, badRange, wrongCert,
        # winnerChanged, costViolations, maxError.
        totals=[sum(row[i] for row in rows.values()) for i in range(8)]
        audited,certified,margin,span,bad_range,wrong_cert,changes,violations=totals
        maximum=max(row[8] for row in rows.values())
        equal=all(filecmp.cmp(args.audit/f'agg8_reference_audit-{d}.{ext}',
                              args.primary/f'agg8_cumulative-{d}.{ext}',shallow=False) for ext in ['disp','xyz'])
        writer.writerow([d,audited,certified,certified/audited,margin,span,audited-certified,bad_range,wrong_cert,changes,violations,maximum,int(equal)])
        if bad_range or wrong_cert or violations or not equal: raise SystemExit(f'D={d}: audit failed')
    if set(stripes)!={64,128,256}: raise SystemExit('missing D')

if __name__=='__main__': main()
