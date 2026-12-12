"""Count the data in the Lean sources. This descriptive check is independent of the proof."""
from pathlib import Path
from collections import Counter, defaultdict
import re

root=Path(__file__).resolve().parents[1]/'Borcea'
def quartic():
    N=2048
    layers=Counter()
    def visit(a,c,t,k):
        b,d=a+t,c+t
        p,q=6*b**2*d**2,6*b**4
        z=max(N**4,p,q)
        A=2*a*(z-p)+c*(z-q)
        R=57*N**2*z-17*N**6-640*c**2*a**4
        D=4*d**2*N**2-b**2*(4*d-N)**2
        if N**3<4*c*a*a or 47**2*4*d*d*N*N<50**2*D or (2*d*R)**2<(40*A)**2*D:
            layers[k]+=1
            return
        if k==9: raise ValueError((a,c,t))
        for x in (a,a+t//2):
            for y in (c,c+t//2):
                visit(x,y,t//2,k+1)
    visit(512,512,1536,0)
    print('Quartic bisection from the entire square, leaves by depth',sorted(layers.items()))
    print('Total quartic leaves',sum(layers.values()))

def rules():
    pool=set()
    cells=0
    for p in sorted(root.glob('Pool*.lean')):
        for line in p.read_text().splitlines():
            if line.startswith('supportRow '):
                h=int(line.split()[1][4:])
                if h in pool:raise ValueError(h)
                pool.add(h)
                cells+=len(line.split('"')[1].split())-5
    print(len(pool),'support rows,',cells,'cells')
    counts=defaultdict(Counter)
    ids=defaultdict(set)
    endpoints=defaultdict(set)
    for p in sorted(root.glob('Batch*I*.lean')):
        m=int(p.stem[5:7])
        c=counts[m]
        c['trees']+=p.read_text().count('theorem partOK')
        for line in p.read_text().splitlines():
            if line.startswith('ruleTree '):
                for cmd in line.split('"')[3].split(';'):
                    if cmd in ('A','R','I'): c['splits']+=1
                    elif cmd=='O': c['omitted']+=1
                    else:
                        tag,b,e,u,*xs=cmd.split()
                        if tag!='L' or len(xs)%3: raise ValueError(p)
                        if e!='-1':endpoints[m].add(int(e))
                        if int(b)>15000000000:
                            c['rotation']+=1
                            if xs or not u.startswith('+'): raise ValueError(p)
                        else:
                            c['quadrature']+=1
                            c['samples']+=len(xs)//3
                            ids[m].update(int(t) for t in [u,*xs[1::3]] if t!='-1')
            else:
                c['splits']+=line.count('Solved.cut')
    used=set().union(*ids.values())
    if used!=pool: raise ValueError("Unused or missing support rows")
    # Degree seven has a separate Lean constructor representation.
    for p in sorted(root.glob('SevenData[0-9][0-9].lean')):
        t=p.read_text()
        c=counts[6]
        c['trees']+=1
        c['splits']+=sum(t.count(v) for v in ['.cutA ','.cutL ','.cutI '])
        c['omitted']+=t.count('.omit')
        c['quadrature']+=t.count('.leaf ')
        c['samples']+=t.count('⟨(.unit ')+t.count('⟨(.plane ')
    print('n trees splits omitted quadrature rotation leaves samples')
    def report(label,group):
        c=sum((counts[m] for m in group),Counter())
        s=set().union(*(ids[m] for m in group))
        e=set().union(*(endpoints[m] for m in group))
        if s-pool: raise ValueError(s-pool)
        leaves=c['omitted']+c['quadrature']+c['rotation']
        if leaves!=c['trees']+c['splits']:raise ValueError(c)
        print(label,c['trees'],c['splits'],c['omitted'],c['quadrature'],c['rotation'],leaves,c['samples'])
    for m in sorted(counts):report(m+1,[m])
    report('5–6',[4,5])
    report('8–31',range(7,31))
    report('5–31',sorted(counts))

if __name__=='__main__':
    quartic()
    rules()
