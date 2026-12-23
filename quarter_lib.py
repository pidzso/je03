# Module of quarter_check.py and quarter_rotation.py: Proposition 6.1, written separately from build_from_quarter.py. Orbits of the
# group Gamma are found by applying all its elements.
class Red:
    def __init__(s,n):
        assert n%4==0; s.n=n; s.m=n//4; s.q=n-1; s.h=n//2; s.inf=n-1
    def sg(s,a,z,k):
        return a if a==s.inf else ((-a if z%2 else a)+k)%s.q
    def g(s,k,z,w,p): return (s.sg(p[0],z,k),(p[1]+z)%4,(p[2]+w)%s.m)
    def psi(s,p): return s.g(0,1,0,p)
    def num(s,p): return p[0]*s.n+p[1]*s.m+p[2]
    def orbit(s,P,Q):  # brute force canonical orbit name: smallest image
        best=None
        for z in range(4):
            for w in range(s.m):
                for k in range(s.q):
                    a,b=s.num(s.g(k,z,w,P)),s.num(s.g(k,z,w,Q)); e=(min(a,b),max(a,b))
                    if best is None or e<best: best=e
        return best
    def full(s,quarter):  # quarter: dict (x,y)->point, x,y<h ; L(delta c)=psi(L(c))
        L=dict(quarter); cur=dict(quarter)
        for _ in range(3):
            cur={(y,s.n-1-x):s.psi(p) for (x,y),p in cur.items()}; L.update(cur)
        assert len(L)==s.n**2
        return L
    def reps(s,L):
        h=s.h; r=[]
        for x in range(h):
            for y in range(h):
                if x+1<h: r.append((L[x,y],L[x+1,y]))
                r.append((L[x,y],L[x,y+1]))   # y+1=h is the crossing
        return r
    def cond(s,quarter):
        L=s.full(quarter)
        if len(set(L.values()))!=s.n**2: return False,'not a bijection'
        r=s.reps(L); assert len(r)==s.n*(s.n-1)//2
        for P,Q in r:
            if P[0]==Q[0] or P[1:]==Q[1:]: return False,'edge not in D'
        o={s.orbit(P,Q) for P,Q in r}
        return len(o)==len(r),'%d orbits of %d'%(len(o),len(r))
    def design(s,quarter):
        n=s.n;L=s.full(quarter);G=[]
        for k in range(s.q):
            for w in range(s.m):
                G.append([[s.num(s.g(k,0,w,L[x,y])) for y in range(n)] for x in range(n)])
        for i in range(s.h):
            H=[i]
            for j in range(1,n): H.append((H[-1]+(j if j%2 else -j))%n)
            assert len(set(H))==n
            G.append([[a*n+b for b in H] for a in H])
        return G
def verify(n,G):
    N=n*n; seen=set(); 
    if len(G)*4!=n*(n+1): return False,'copies %d'%len(G)
    for g in G:
        if sorted(v for r in g for v in r)!=list(range(N)): return False,'grid not spanning'
        for x in range(n):
            for y in range(n):
                for X,Y in ((x+1,y),(x,y+1)):
                    if X<n and Y<n:
                        e=frozenset((g[x][y],g[X][Y]))
                        if e in seen: return False,'edge repeated'
                        seen.add(e)
    return len(seen)==N*(N-1)//2,'%d copies, %d edges of %d'%(len(G),len(seen),N*(N-1)//2)
def load(f):
    L=open(f).read().split('\n'); n=int(L[0]); G=[]
    for l in L[1:]:
        if l.strip():
            v=list(map(int,l.split())); assert len(v)==n*n; G.append([v[i*n:i*n+n] for i in range(n)])
    return n,G
