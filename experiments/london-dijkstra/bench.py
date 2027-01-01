"""Run from this directory with london-routing and the build directory as arguments."""
import array, csv, hashlib, os, statistics, struct, subprocess, sys, tempfile
from pathlib import Path

root, build = map(Path, sys.argv[1:])
data = (root/'data/input.bin').read_bytes()
n,m,q,_ = struct.unpack_from('<4Q',data)
routes = [(1445,290),(7125,3905),(1200,286)]
with (root/'corners/data/timings.csv').open() as f:
    signatures = {int(row['scene']):row['signature'] for row in csv.DictReader(f)}
names = ['patched','a-blood','quad']
cpu = int(os.getenv('CPU', min(os.sched_getaffinity(0))))
os.sched_setaffinity(0, {cpu})

def trial(i,name,trace=0):
    u,v = routes[i-1]
    payload = struct.pack('<4Q',n,m,1,trace)+data[32:-8*q]+struct.pack('<Q',u<<32|v)
    with tempfile.TemporaryFile() as f:
        f.write(payload)
        f.seek(0)
        a = array.array('Q',subprocess.check_output([build/name],stdin=f))
    d,k,count,ns = a[:4]
    if not trace:
        assert len(a)==4+k and (a[:3]+a[4:])==ref[i]
        return ns
    ts = a[5+k::2]
    assert len(a)==4+k+2*count and ts[-1]<=ns and list(ts)==sorted(ts)
    sig = hashlib.sha256((a[:3]+a[4:4+k]+a[4+k::2]).tobytes()).hexdigest()
    assert sig==signatures[i],(i,name,sig)
    return a[:3]+a[4:4+k]

ref = {i:trial(i,"a-rust",1) for i in range(1,4)}
for name in names:
    trial(1,name)
samples = {(i,name):[] for i in range(1,4) for name in names}
with open(os.getenv('RESULTS','results.csv'),'w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['scene','iteration','binary','ns'])
    for r in range(21):
        for j in range(3):
            i = 1+(r+j)%3
            start = (r+i)%3
            for name in names[start:]+names[:start]:
                ns = trial(i,name)
                samples[i,name].append(ns)
                w.writerow([i,r+1,name,ns])
for key,x in samples.items():
    print(*key, statistics.median(x)/1e6, 'ms')
