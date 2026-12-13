import subprocess, sys, re
L, syms = sys.argv[1], sys.argv[2]
rows=[]
for line in open(syms):
    a, sz, t, name = line.split()
    a=int(a,16); sz=int(sz,16)
    if sz == 0 or sz > 4096: continue
    out = subprocess.run(['llvm-objdump','-d','--no-show-raw-insn',f'--start-address={a}',f'--stop-address={a+sz}',L],capture_output=True,text=True).stdout
    ins=[l.split('\t') for l in out.splitlines() if re.match(r'^\s*[0-9a-f]+:\s*\t',l)]
    mn=[x[1].strip() for x in ins if len(x)>1]
    calls=sum(1 for m in mn if m in ('bl','blr'))
    # tail branches out of the function
    outb=0
    for x in ins:
        if len(x)>2 and x[1].strip()=='b':
            m=re.match(r'0x([0-9a-f]+)', x[2].strip()) or re.match(r'([0-9a-f]+)', x[2].strip())
            if m:
                tgt=int(m.group(1),16)
                if not (a<=tgt<a+sz): outb+=1
    rows.append((name, sz//4, calls, outb, sum(1 for m in mn if m.startswith('b.') or m in ('cbz','cbnz','tbz','tbnz'))))
for r in sorted(rows, key=lambda r:(r[2]+r[3]>0, r[0])):
    print(*r, sep='\t')
