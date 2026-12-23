# Second program for Proposition 7.5, written separately from torus_prime_quotient.py: builds the design in memory for each pair (m,p)
# and checks it edge by edge. Every array is checked before use (columns, row sums).
# usage: python torus_prime_quotient_second.py     15 pairs (m,p)
import time
import numpy as np
def check(D,N):
    """reads only the arrays: D shape (t,m,n)"""
    t,m,n=D.shape
    if m*n!=N or 4*t!=N-1: return "BAD count"
    for T in D:
        if not np.array_equal(np.sort(T.ravel()),np.arange(N)): return "BAD not spanning"
    a=np.concatenate([D.ravel(),D.ravel()]).astype(np.int64)
    b=np.concatenate([np.roll(D,-1,1).ravel(),np.roll(D,-1,2).ravel()]).astype(np.int64)
    c=np.sort(np.minimum(a,b)*N+np.maximum(a,b))
    if (a==b).any(): return "BAD loop"
    if len(c)!=N*(N-1)//2 or (c[1:]==c[:-1]).any(): return "BAD edge repeated or missing"
    return "VALID"
def walecki(m):  # hamilton cycles of K_m, m odd
    h=(m-1)//2; r=2*h; out=[]
    for i in range(h):
        z=[0]
        for k in range(1,h+1):
            z.append(k)
            if k<h: z.append(-k)
        out.append([r]+[(i+a)%r for a in z])
    E=set(frozenset((c[j],c[(j+1)%m])) for c in out for j in range(m))
    assert len(E)==m*(m-1)//2 and all(len(set(c))==m for c in out)
    return out
def zerosum(H,k,p):  # k elements of H with sum 0 (dp)
    lay=[{0:None}]
    for i in range(k):
        d={}
        for s in lay[-1]:
            for x in H: d.setdefault((s+x)%p,x)
        lay.append(d)
    if 0 not in lay[k]: return None
    s=0; r=[]
    for i in range(k,0,-1): x=lay[i][s]; r.append(x); s=(s-x)%p
    return r
def widen(A,m,p):
    A=[list(r) for r in A]
    for r in A:
        while len(r)<m: r+=[r[0],-r[0]%p]
    return A
def isarr(A,R,m,p,zero):
    return len(A)==len(R) and all(sorted(r[x]%p for r in A)==sorted(R) for x in range(m)) and all((sum(r)%p==0)==zero for r in A)
def three(a,b,p): 
    r=(a,b,-a-b); L=[tuple(r[(i+j)%3] for j in range(3)) for i in range(3)]
    return [[s*x%p for x in q] for q in L for s in(1,-1)]
P4=[(1,-4,3),(2,-3,1),(3,1,-4),(4,-2,-2)]
P5=[(-5,1,4),(-4,-1,5),(-3,2,1),(-2,4,-2),(-1,5,-4),(1,-4,3),(2,3,-5),(3,-5,2),(4,-3,-1),(5,-2,-3)]   # as printed in Lemma 7.6
def pm(L,p,c=1): return [[s*c*x%p for x in q] for q in L for s in(1,-1)]
def families(m,p,P5):
    q=(p-1)//4; H=sorted({pow(x,4,p) for x in range(1,p)}); Sq=sorted({x*x%p for x in range(1,p)})
    if m==3 and p==29:
        return pm(P4,p)+three(6,7,p), pm(P4,p,5), [[0]*3]+three(5,9,p)
    if m==3 and p==41:
        X1=[[6*x%p for x in r] for r in P5]; return pm(P4,p)+three(5,8,p)+three(7,9,p), [[0]*3]+X1, X1
    r=zerosum(H,m,p)
    if r is None: return None
    v=next(x for x in range(2,p) if x not in Sq)
    X1=[[v*g*y%p for y in r] for g in H]
    return widen([[g*y%p for y in(9,16,-25)] for g in Sq],m,p), [[0]*m]+X1, X1
def zeroall(p,m): return [[u*c%p for c in [1,1,-2]+[1,-1]*((m-3)//2)] for u in range(p)]
def unit(R,m):
    R=sorted(R)
    if R[0]==0:
        c=R[1]; return [[c]+[0]*(m-1),[0]+[c]*(m-1)]+[[x]*m for x in R[2:]]
    return [[x]*m for x in R]
def trip(L,first):
    T=list(first); 
    while len(T)<L: T+=[(0,1,-1),(0,-1,1)]
    return T
def build(m,p,P5=P5):
    q=(p-1)//4;h=(m-1)//2;n=m*p
    f=families(m,p,P5)
    S=[r[0] for r in f[0]];X=[r[0] for r in f[1]];X1=[r[0] for r in f[2]]
    for A,R,k in zip(f,(S,X,X1),(2*q,q+1,q)):
        assert len(set(R))==k and isarr(A,R,m,p,True),("array",m,p,k)
    assert not set(S)&(set(X)|set(X1))
    W=walecki(m); out=[]
    def pt(i,j,u,v,w): return (W[i][u%m]*m+W[j][v%m])*p+w%p
    def tor(i,j,xs,ys):
        T=np.empty((m,n),np.int64); a=(0,0,0)
        for x in range(m):
            b=a
            for y in range(n):
                T[x,y]=pt(i,j,*b); s=ys[y%len(ys)]; b=(b[0]+s[0],b[1]+s[1],b[2]+s[2])
            assert (b[0]-a[0])%m==0 and (b[1]-a[1])%m==0 and (b[2]-a[2])%p==0
            s=xs[x]; a=(a[0]+s[0],a[1]+s[1],a[2]+s[2])
        assert a[0]%m==0 and a[1]%m==0 and a[2]%p==0
        out.append(T)
    O=trip(m,[(0,1,-1),(1,-1,0),(-1,0,1)]); U=trip(p,[(1,0,-1),(1,0,-1),(-1,1,0)])
    for g in range(1,2*q+1):
        for l in range(3):
            tor(0,0,[(1,O[x][l],f[0][g-1][x]) for x in range(m)],[(0,U[y][l],g) for y in range(p)])
    def block(i,j,g1,P,g2,Q):
        assert len(P)==len(Q)
        for a,b in zip(P,Q): tor(i,j,[(*g1,c) for c in a],[(*g2,c) for c in b])
    C=set(range(p))-set(S); e,F,pl,mi=(1,0),(0,1),(1,1),(1,-1)
    Y=C-set(X1); c0=max(Y)
    block(0,0,e,f[1],pl,unit(Y,m)); block(0,0,pl,f[2],mi,unit(Y-{c0},m))
    block(0,0,F,[[0]*m],mi,[[c0]*m]); block(0,0,mi,f[2],e,unit(C-set(X),m))
    Z=zeroall(p,m);V=unit(range(p),m)
    assert isarr(Z,list(range(p)),m,p,True) and isarr(V,list(range(p)),m,p,False)
    for i in range(h):
        for j in range(h):
            if i or j: block(i,j,pl,Z,mi,V)
    for i in range(1,h): block(i,i,e,Z,F,V)
    return np.array(out)
if __name__=="__main__":
    a=[3,13,3,29,3,37,3,41,3,53,3,97,3,101,5,13,5,17,5,29,5,97,7,13,7,17,9,13,11,13]
    ok=0
    for m,p in zip(a[::2],a[1::2]):
        t0=time.time(); D=build(m,p); N=m*m*p
        r=check(D,N); ok+=r=="VALID"; B=D.copy(); B[0,0,0],B[0,0,1]=D[0,0,1],D[0,0,0]
        G=D.copy(); G[1]=G[0]
        print("(%d,%d)"%(m,p),"tori",len(D),"edges",N*(N-1)//2,r,"| controls: two labels swapped",check(B,N),"; a torus repeated",check(G,N),"%.1fs"%(time.time()-t0),flush=True)
    print("instances",len(a)//2,"valid",ok,"RESULT","PASS" if ok==len(a)//2 else "FAIL")
    try: build(3,41,[(-5,1,4),(-4,-1,5),(-3,1,2)]+P5[3:]); print("control: spoiled rows accepted")
    except AssertionError as x: print("control, the ten rows for +-{1,...,5} with two entries exchanged: rejected",x)
