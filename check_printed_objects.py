# Recomputes every design printed in the paper from the source je03.tex itself: Figures 1, 2, 3 and Tables 1, 2; compares the
# developed designs with the label files; counts the labellings for n=4 of Section 6; checks the orbit rule of Section 6.
# usage: python check_printed_objects.py
import re,itertools,copy
tex=open('je03.tex',encoding='utf-8').read()
def gridedges(g):
    R=len(g);C=len(g[0])
    for i in range(R):
        for j in range(C):
            if j+1<C: yield g[i][j],g[i][j+1]
            if i+1<R: yield g[i][j],g[i+1][j]
def toredges(g):
    R=len(g);C=len(g[0])
    for i in range(R):
        for j in range(C):
            yield g[i][j],g[i][(j+1)%C]; yield g[i][j],g[(i+1)%R][j]
def check(gs,N,ef):
    seen=set();tot=0
    for g in gs:
        if sorted(sum(g,[]))!=list(range(N)): return False,'not spanning'
        for a,b in ef(g):
            tot+=1;seen.add((min(a,b),max(a,b)))
    return tot==len(seen)==N*(N-1)//2,(len(gs),tot,len(seen))
def swap(g):
    h=copy.deepcopy(g);h[0][0],h[1][1]=h[1][1],h[0][0];return h
# Figure 1
blocks=re.findall(r'\\foreach \\row \[count=\\i\] in \{(\{.*\})\}\n',tex[tex.index('sec:seven}'):tex.index('fig:seven}\n\\end')])
rows=[[list(map(int,r.split(','))) for r in re.findall(r'\{([\d,]+)\}',b)] for b in blocks]
A,B=rows
tr=lambda g,t:[[v//7*7+(v+t-v//7*7)%7 for v in r] for r in g]
print('Figure 1',check([tr(g,t) for g in (A,B) for t in range(7)],49,gridedges))
print(' control',check([tr(g,t) for g in (swap(A),B) for t in range(7)],49,gridedges))
def orb(a,b):
    if a//7>b//7:a,b=b,a
    d=((b%7)-(a%7))%7
    if a//7==b//7:d=min(d,7-d)
    return a//7,b//7,d
print(' orbits',len({orb(*e) for g in(A,B) for e in gridedges(g)}))
def same(f,gs,ef):  # equal as sets of edge sets
    L=[list(map(int,l.split())) for l in open(f) if l.strip()];c=len(gs[0][0]);fs=lambda g:frozenset(frozenset(e) for e in ef(g))
    return {fs(g) for g in gs}=={fs([v[i:i+c] for i in range(0,len(v),c)]) for v in L[1:]}
print(' equal to data/k49_design_1.txt',same('data/k49_design_1.txt',[tr(g,t) for g in (A,B) for t in range(7)],gridedges),'; control, to data/k49_design_2.txt',same('data/k49_design_2.txt',[tr(g,t) for g in (A,B) for t in range(7)],gridedges))
# Figure 2
sec=tex[tex.index('\\foreach \\data'):tex.index('\\begin{scope}[xshift=\\s cm]')]
Ms=re.findall(r'\{\{(\{[\d,\{\}]+\})\}\}/[\d.]+/(\d\d)/(\d\d)/(\d\d)/(\d\d)/M_',sec)
def fig2(Ms):
    E=set();tot=0;sq=0;ok=True;side={}
    for m,l,t,r,b in Ms:
        g=[re.findall(r'\d\d',x) for x in re.findall(r'\{([\d,]+)\}',m)]
        P=[[(int(v[0]),int(v[1])) for v in row] for row in g]
        assert sorted(sum(P,[]))==[(x,y) for x in range(4) for y in range(4)]
        def cl(p,q):
            u=(p[0]^q[0],p[1]^q[1])
            if u[1]==0:return (1,0)
            if u[0]==0:return (0,1)
            return (1,1) if u[0]==u[1] else None
        for p,q in gridedges(P):
            tot+=1;E.add(frozenset((p,q)))
            if cl(p,q) is None: ok=False
        for i in range(3):
            for j in range(3):
                c=[cl(P[i][j],P[i][j+1]),cl(P[i][j+1],P[i+1][j+1]),cl(P[i+1][j+1],P[i+1][j]),cl(P[i+1][j],P[i][j])]
                sq+=1
                if None in c or sum(x[0] for x in c)%2 or sum(x[1] for x in c)%2: ok=False
        for lab,pts in ((l,[r_[0] for r_ in P]),(t,P[0]),(r,[r_[3] for r_ in P]),(b,P[3])): side.setdefault(lab,[]).extend(pts)
        ok&=(l!=t)and(r!=b)
    pf=all(len(v)==16==len(set(v)) for v in side.values()) and len(side)==3
    return tot,len(E),sq,ok,pf
print('Figure 2 edges, distinct, squares, (S) and independence, partition of the points by the sides:',fig2(Ms))
m=Ms[1];print(' control',fig2([Ms[0],(m[0],m[2],m[1],m[3],m[4]),Ms[2]]))
# Figure 3
sec=tex[tex.index('sec:twelve}'):tex.index('fig:twelve}\n')]
bl=sec[sec.index('\\foreach \\row [count=\\i] in {\n'):sec.index('\\foreach \\v')]
q=[]
for line in bl.split('\n')[1:]:
    t=re.findall(r'\{(\\infty|\d+),(\d),(\d)\}',line)
    if t:q.append([(None if a=='\\infty' else int(a),int(s),int(u)) for a,s,u in t])
dotted=[tuple(map(int,x)) for x in re.findall(r'\{(\d+),(\d),(\d)\}',sec[sec.index('\\foreach \\v'):])]
def g(P,k,z,w,n,m):
    a,s,t=P;return (None if a is None else ((-1)**z*a+k)%(n-1),(s+z)%4,(t+w)%m)
def quarter(q,n):
    m=n//4;h=n//2;L={}
    for x in range(h):
        for y in range(h):
            c=(x,y);P=q[x][y]
            for _ in range(4):
                L[c]=P;c=(c[1],n-1-c[0]);P=g(P,0,1,0,n,m)
    return L
def orbkey(P,Q,m,n):
    if P[0] is None:return ('i',(Q[1]-P[1])%4,(Q[2]-P[2])%m)
    if Q[0] is None:return orbkey(Q,P,m,n)
    f=lambda P,Q:(((-1)**P[1]*(Q[0]-P[0]))%(n-1),(Q[1]-P[1])%4,(Q[2]-P[2])%m)
    return min(f(P,Q),f(Q,P))
def cond(q,n):
    m=n//4;h=n//2;L=quarter(q,n)
    if len(set(L.values()))!=n*n:return False
    rep=[((x,y),(x,y+1)) for x in range(h) for y in range(h-1)]+[((y,x),(y+1,x)) for x in range(h) for y in range(h-1)]+[((x,h-1),(x,h)) for x in range(h)]
    ks=set()
    for c,d in rep:
        P,Q=L[c],L[d]
        if P[0]==Q[0] or P[1:]==Q[1:]:return False
        k=orbkey(P,Q,m,n)
        if k in ks:return False
        ks.add(k)
    return len(ks)==n*(n-1)//2
def walecki(n): # even: path i,i+1,i-1,...
    out=[]
    for i in range(n//2):
        p=[i]
        for j in range(1,n//2+1):
            p.append((i+j)%n)
            if j<n//2:p.append((i-j)%n)
        assert len(set(p))==n and p[-1]==(i+n//2)%n
        out.append(p)
    assert len({frozenset(e) for p in out for e in zip(p,p[1:])})==n*(n-1)//2
    return out
def develop(q,n):
    m=n//4;L=quarter(q,n);idx=lambda P:(n-1 if P[0] is None else P[0])*n+P[1]*m+P[2]
    gs=[[[idx(g(L[x,y],k,0,w,n,m)) for y in range(n)] for x in range(n)] for k in range(n-1) for w in range(m)]
    for p in walecki(n): gs.append([[a*n+b for b in p] for a in p])
    return gs
print('Figure 3 rows',len(q),[len(r) for r in q],'cond',cond(q,12),'design',check(develop(q,12),144,gridedges))
print(' equal to data/k144_design.txt',same('data/k144_design.txt',develop(q,12),gridedges))
print(' dotted column',[g(q[5][x],0,1,0,12,3) for x in range(6)]==dotted)
bad=copy.deepcopy(q);bad[0][0],bad[3][3]=bad[3][3],bad[0][0];print(' control',cond(bad,12),check(develop(bad,12),144,gridedges))
# rule vs brute-force orbits, n=4,8,12
for n in (4,8,12):
    m=n//4;pts=[(a,s,t) for a in list(range(n-1))+[None] for s in range(4) for t in range(m)]
    cls={}
    for P,Q in itertools.combinations(pts,2):
        if P[0]!=Q[0] and P[1:]!=Q[1:]: cls.setdefault(orbkey(P,Q,m,n),set()).add(frozenset((P,Q)))
    good=len(cls)==n*(n-1)//2 and all(len(v)==n*(n-1) for v in cls.values())
    for v in cls.values():
        P,Q=tuple(next(iter(v)))
        o={frozenset((g(P,k,z,w,n,m),g(Q,k,z,w,n,m))) for k in range(n-1) for z in range(4) for w in range(m)}
        good&=(o==v)
    print('orbit rule n=%d'%n,good,len(cls))
cnt=0;tot=0
for pr in itertools.permutations([0,1,2,None]):
    for z in itertools.product(range(4),repeat=4):
        l=[g((a,0,0),0,zz,0,4,1) for a,zz in zip(pr,z)];tot+=1
        cnt+=cond([l[:2],l[2:]],4)
print('n=4: labellings of the quarter that satisfy the hypothesis:',cnt,'of',tot)
# Table 1
sec=tex[tex.index('\\label{prop:lift}'):tex.index('\\label{tab:small}')]
for m,n,p,body in re.findall(r'\$\((\d+),(\d+)\)\$, \$\\pi=(\d+)\$ &\n\\begin\{tabular\}\[t\]\{.*?\n(.*?)\n\\end\{tabular\}',sec,re.S):
    m,n,p=int(m),int(n),int(p);N=m*n
    T=[list(map(int,r.split('&'))) for r in body.replace('\n','').split('\\\\')]
    mv=lambda v,t:v if v==N-1 else v//p*p+(v%p+t)%p
    dev=lambda T,o:[[[mv(v,t) for v in r] for r in T] for t in range(o,o+(N-1)//4)]
    print('Table 1',m,n,p,[len(T),len(T[0])],check(dev(T,0),N,toredges),'equal to the file',same('data/torus_%d_%d.txt'%(m,n),dev(T,0),toredges),'control',check(dev(swap(T),0),N,toredges))
# Table 2
sec=tex[tex.index('$p$ & $3$ summands'):tex.index('\\label{tab:fourth}')]
have={}
for line in sec.split('\n')[1:]:
    if '&' not in line:continue
    c=line.replace('\\\\','').split('&');pp=int(c[0]);H={pow(x,4,pp) for x in range(1,pp)}
    for ln,cell in zip((3,4,5,7),c[1:]):
        v=[int(x) for x in re.findall(r'\d+',cell)]
        if v: assert len(v)==ln and sum(v)%pp==0 and set(v)<=H,(pp,v); have.setdefault(pp,set()).add(ln)
print('Table 2 lengths of the zero sums',have)
print(' primes',[x for x in range(13,97,4) if all(x%d for d in range(2,x))])
for pp in have:
    H={pow(x,4,pp) for x in range(1,pp)};cov=set(have[pp])
    R=[{0}]
    for k in range(1,pp):R.append({(a+b)%pp for a in R[-1] for b in H})
    fails=[k for k in range(3,pp,2) if 0 not in R[k]]
    for k in range(3,pp):cov|={k} if any(k-j in cov for j in list(have[pp])) else set()
    print('  p',pp,'odd m<p with no m fourth powers of sum 0',fails,'odd m not reached from the table',[k for k in range(3,pp,2) if k not in cov])
