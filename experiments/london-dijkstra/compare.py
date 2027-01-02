"""Compare all 10,000 untraced queries in alternating blocks on CPU 3."""
import array,csv,os,struct,subprocess,sys
from pathlib import Path
root,build=map(Path,sys.argv[1:])
os.sched_setaffinity(0,{int(os.getenv('CPU','3'))})
data=(root/'data/input.bin').read_bytes()
n,m,q,tr=struct.unpack_from('<4Q',data)
assert q==10000 and tr==0
ref=list(map(int,(root/'data/reference-mm.txt').read_text().split()))
names=['a-rust','a-blood','quad']
N=250
def run(name,payload):
 a=array.array('Q',subprocess.check_output([build/name],input=payload))
 t=a[N*4-1]
 del a[3:N*4:4]
 return t/1e6,a
samples={k:[] for k in names}
with open('blocks.csv','w') as f:
 w=csv.writer(f);w.writerow(['start',*names])
 for i in range(q//N):
  start=i*N
  payload=struct.pack('<4Q',n,m,N,0)+data[32:-8*q]+data[-8*q:][8*start:8*(start+N)]
  if i==0:
   for k in names:run(k,payload)
  baseline=None
  for k in names[i%len(names):]+names[:i%len(names)]:
   t,a=run(k,payload)
   assert list(a[:3*N:3])==ref[start:start+N]
   if baseline is None:baseline=a
   assert a==baseline
   samples[k].append(t)
  w.writerow([start,*[samples[k][-1] for k in names]])
  f.flush()
for name, times in samples.items():
    total = sum(times)
    saved = 100 * (1 - sum(samples['quad']) / total)
    print(f'{name}: {total / 1000:.3f} s', f'(quad saves {saved:.1f}%)' if name != 'quad' else '')
