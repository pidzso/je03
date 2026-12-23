# Module of torus_constructions.py: the constructions of Theorem B (square, power) and Proposition 7.2 (lift), and a checker that
# reads only label arrays.
import numpy as np
def walecki(n):
    """(n-1)/2 Hamilton cycles of K_n, n odd, as vertex lists; checked."""
    h=(n-1)//2; M=n-1; out=[]
    for i in range(h):
        z=[i]
        for t in range(1,h+1):
            z.append((i+t)%M)
            if t<h: z.append((i-t)%M)
        out.append(np.array([n-1]+z))
    s=set()
    for c in out:
        assert sorted(c)==list(range(n))
        for a,b in zip(c,np.roll(c,-1)): s.add(frozenset((int(a),int(b))))
    assert len(s)==n*(n-1)//2
    return out
def verify(N,copies,dims):
    """copies: iterable of flat label arrays, row-major for dims. Every copy a bijection of 0..N-1,
    every edge of K_N exactly once, right number of copies. Returns (ok,msg)."""
    seen=np.zeros(N*N,dtype=bool); cnt=0; tot=0
    assert int(np.prod(dims))==N and all(d>=3 for d in dims)
    for A in copies:
        A=np.asarray(A,dtype=np.int64).ravel()
        if len(A)!=N or not (A.min()==0 and A.max()==N-1 and np.bincount(A,minlength=N).max()==1): return False,'not a bijection, copy %d'%cnt
        B=A.reshape(dims)
        for ax in range(len(dims)):
            C=np.roll(B,-1,axis=ax)
            idx=(np.minimum(B,C)*N+np.maximum(B,C)).ravel()
            if seen[idx].any(): return False,'repeated edge, copy %d'%cnt
            seen[idx]=True; tot+=N
        cnt+=1
    if tot!=N*(N-1)//2 or int(seen.sum())!=tot: return False,'edges %d of %d'%(tot,N*(N-1)//2)
    return True,'%d copies, %d edges'%(cnt,tot)
def load(f):
    L=open(f).read().split('\n'); d=tuple(map(int,L[0].split()))
    return d,[np.array(list(map(int,x.split()))) for x in L[1:] if x.strip()]
def pm(L,s):  # signs with sum s
    assert L%2==1 and s%2 and abs(s)<=L
    return [1]*((L+s)//2)+[-1]*((L-s)//2)
def U(L): return [(1,0,-1),(1,0,-1),(-1,1,0)]+[(0,1,-1),(0,-1,1)]*((L-3)//2)
def O(L): return [(0,1,-1),(1,-1,0),(-1,0,1)]+[(0,1,-1),(0,-1,1)]*((L-3)//2)
def square(n):
    H=walecki(n); h=len(H); x,y=np.meshgrid(np.arange(n),np.arange(n),indexing='ij')
    for i in range(h): yield H[i][x]*n+H[i][y]
    for i in range(h):
        for j in range(h): yield H[i][(x+y)%n]*n+H[j][(x-y)%n]
def power(n,k):
    """list of (N,)-arrays indexed row-major by Z_n^d"""
    G=[c for c in walecki(n)]; N=n; d=1
    for _ in range(k):
        new=[]; g=np.indices((n,)*(2*d))
        w=[n**(d-1-t) for t in range(d)]
        for A in G:
            new.append((A[sum(w[t]*g[t] for t in range(d))]*N+A[sum(w[t]*g[d+t] for t in range(d))]).ravel())
        for A in G:
            for B in G:
                for s in range(d):
                    # coordinates (u_a,v_a): point sum u_a(e_a+e'_{a+s}) + v_a(e_a-e'_{a+s})
                    p=[(g[a]+g[d+a])%n for a in range(d)]; q=[None]*d
                    for a in range(d): q[(a+s)%d]=(g[a]-g[d+a])%n
                    new.append((A[sum(w[t]*p[t] for t in range(d))]*N+B[sum(w[t]*q[t] for t in range(d))]).ravel())
        G=new; N=N*N; d*=2
    return N,(n,)*d,G
def plane(m,r,kind):
    """Hamilton cycles of Cay(Z_m x Z_r; e+-f [,f or e]) as lists of (x,y)"""
    if kind=='e': return [[(x,y) for (y,x) in c] for c in plane(r,m,'f')]
    seq=[(a,-a) for a in pm(r,1)] if kind=='' else U(r)
    out=[]
    for l in range(len(seq[0])):
        x=0; c=[]
        for t in range(m*r):
            c.append((x%m,t%r)); x+=seq[t%r][l]
        assert x%m==0 and len(set(c))==m*r
        out.append(c)
    return out
def lift(m,n,base,r):
    base=[np.asarray(A).reshape(m,n) for A in base]; R=[A for A in square(r)]
    for i,T in enumerate(base):
        for j,Rj in enumerate(R):
            for half in (1,2):
                if half==1: k1=k2='e' if j==0 else ''
                else: k1=k2='f' if i==0 else ''
                As=plane(m,r,k1); Bs=plane(n,r,k2); assert len(As)==len(Bs)
                for A,B in zip(As,Bs):
                    a=np.array(A); b=np.array(B)
                    t=T[a[:,0][:,None],b[:,0][None,:]]
                    if half==1: s=Rj[a[:,1][:,None],b[:,1][None,:]]
                    else: s=Rj[b[:,1][None,:],a[:,1][:,None]]
                    yield t*(r*r)+s
