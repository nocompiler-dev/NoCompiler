#!/usr/bin/env python3
"""Compare exact and bucket disparity dumps, including invalid classifications.

Depth statistics are for canonical Q (Z=100/d), conditional on both positive
disparities being at least one pixel. No ground-truth accuracy is implied.
"""
import argparse
import array
import collections
import pathlib

def read(path, code):
    data = array.array(code)
    with open(path, "rb") as stream:
        data.frombytes(stream.read())
    return data

def weighted_stats(hist):
    total=sum(hist.values())
    if not total: return (0,0,0)
    mean=sum(k*v for k,v in hist.items())/total
    rank=(99*total+99)//100
    cumulative=0
    for value,count in sorted(hist.items()):
        cumulative+=count
        if cumulative>=rank: return mean,value,max(hist)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("exact",type=pathlib.Path)
    parser.add_argument("bucket",type=pathlib.Path)
    args=parser.parse_args()
    exact=read(args.exact,"h")
    bucket=read(args.bucket,"h")
    if len(exact)!=len(bucket): raise SystemExit("size mismatch")
    pairs=collections.Counter(zip(exact,bucket))
    valid=changed=invalidMismatch=0
    errors=collections.Counter()
    depth=collections.Counter()
    illConditioned=0
    for (a,b),count in pairs.items():
        if (a==-16)!=(b==-16): invalidMismatch+=count
        if a==-16 or b==-16: continue
        valid+=count
        changed+=(a!=b)*count
        errors[abs(a-b)/16]+=count
        if a>=16 and b>=16:
            depth[abs(1600/a-1600/b)]+=count
        else:
            illConditioned+=count
    print("pixels,valid_pairs,invalid_mismatch,changed,disp_mean_px,disp_p99_px,disp_max_px,depth_pairs,ill_conditioned_pairs,depth_mean,depth_p99,depth_max")
    print(",".join(map(str,[len(exact),valid,invalidMismatch,changed,*weighted_stats(errors),sum(depth.values()),illConditioned,*weighted_stats(depth)])))
    if invalidMismatch or (errors and max(errors)>0.25): raise SystemExit(1)
if __name__=="__main__": main()
