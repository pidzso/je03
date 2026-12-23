# Section 6: verifies the grid design of order 12; for n = 4, 8, 12 checks by brute force that no edge has a stabiliser in Gamma; checks
# the hypothesis of Proposition 6.1 for the quarters n = 12 and n = 8 and develops them; counts the labellings for n = 4.
# usage: python quarter_check.py
import itertools
import quarter_lib as R
print('== designs as data')
for f in ('data/k144_design.txt','data/controls/k144_swapped.txt'):
    n,G=R.load(f); print(f,n,R.verify(n,G))
n,G=R.load('data/k144_design.txt')
G[5][3][4],G[5][3][5]=G[5][3][5],G[5][3][4]; print('control swap',R.verify(n,G))
G[5][3][5],G[5][3][4]=G[5][3][4],G[5][3][5]; print('control drop',R.verify(n,G[:-1])); 
v=G[5][3][4]; G[5][3][4]=G[5][3][5]; print('control duplicate label',R.verify(n,G)); G[5][3][4]=v; print('restored',R.verify(n,G))
print('== group facts by brute force')
for n in (4,8,12):
    r=R.Red(n); pts=[(a,s,t) for a in range(n) for s in range(4) for t in range(r.m)]
    Ga={(k,z,w):tuple(r.num(r.g(k,z,w,p)) for p in pts) for k in range(r.q) for z in range(4) for w in range(r.m)}
    assert [r.num(p) for p in pts]==list(range(n*n))
    S=set(Ga.values()); closed=all(tuple(a[b[i]] for i in range(n*n)) in S for a in S for b in S) if n<12 else 'skipped'
    D=[(i,j) for i in range(n*n) for j in range(i) if pts[i][0]!=pts[j][0] and pts[i][1:]!=pts[j][1:]]
    fixed=sum(1 for g in S if g!=tuple(range(n*n)) for i,j in D if {g[i],g[j]}=={i,j})
    seen=set();orb=0;sizes=set()
    for i,j in D:
        if (i,j) in seen: continue
        o={(max(g[i],g[j]),min(g[i],g[j])) for g in S}; seen|=o; orb+=1; sizes.add(len(o))
    print(n,'order',len(S),n*(n-1),'closed',closed,'edges of D',len(D),'non-identity stabilisers',fixed,'orbits',orb,n*(n-1)//2,'sizes',sizes)
print('== quarters'); 
for f,d in (('data/quarter_12.txt','data/k144_design.txt'),('data/quarter_8.txt',None)):
    L=open(f).read().split('\n'); n=int(L[0]); rows=[tuple(map(int,l.split())) for l in L[1:] if l.strip()]; r=R.Red(n)
    print(f,len(rows),'(A,T) all distinct:',len({x[:2] for x in rows})==len(rows)==r.h**2,'ranges',[max(c) for c in zip(*rows)])
    Q={(i//r.h,i%r.h):r.g(0,x[2],0,(x[0],0,x[1])) for i,x in enumerate(rows)}
    g=r.design(Q); print('   hypothesis',r.cond(Q),'design',R.verify(n,g))
    if d:
        nn,g2=R.load(d)
        E=lambda G:{frozenset(frozenset((a[x][y],a[X][Y])) for x in range(n) for y in range(n) for X,Y in ((x+1,y),(x,y+1)) if X<n and Y<n) for a in G}
        e1,e2=E(g),E(g2); print('   common grids with',d,len(e1&e2),'of',len(e1))
    # control: spoil quarter
    Q={(i//r.h,i%r.h):r.g(0,x[2],0,(x[0],0,x[1])) for i,x in enumerate(rows)}
    Q[0,0],Q[0,1]=Q[0,1],Q[0,0]; print('   control, two cells swapped',r.cond(Q),R.verify(n,r.design(Q)))
print('== n=4, all labellings of the quarter'); r=R.Red(4); cnt=0;tot=0
for p in itertools.permutations(range(4)):
    for J in itertools.product(range(4),repeat=4):
        tot+=1; Q={(i//2,i%2):r.g(0,J[i],0,(p[i],0,0)) for i in range(4)}
        c=r.cond(Q)
        if c[0]: cnt+=1; assert R.verify(4,r.design(Q))[0]
print('labellings',tot,'satisfying the hypothesis',cnt)
