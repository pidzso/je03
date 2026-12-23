# Theorem C: builds the decomposition of K_{q^d}, q = 2^k, into copies of the d-fold power of P_q as in Section 5.5 and checks it edge
# by edge. The special set comes from grid_splittings.py and is doubled here by a separate routine; the remaining directions are
# partitioned into bases by augmenting paths (matroid partition); for odd d the powers of a primitive element are used.
# usage: python grid_powers.py k d
import sys, itertools, random
import numpy as np
from grid_splittings import splitting, classes
random.seed(1)
def admissible(k,d):
    q=2**k; S=(q**d-1)//(q-1); return q*S%(2*d)==0
def classtab(C,k,d):
    # difference -> class label ; U = F_2^k blocks of d bits
    t={}
    for c in C:
        for u in range(1,2**k):
            x=0
            for m in range(k):
                if u>>m&1:x^=c<<(m*d)
            t[x]=c
    return t
def check_good(gs,C,k,d):
    q=2**k;N=q**d
    tab=classtab(C,k,d); keys=sorted(tab); idx=-np.ones(N,dtype=np.int32); idx[keys]=np.arange(len(keys)); lab=np.zeros(N,dtype=np.int64)
    for x in keys: lab[x]=tab[x]
    cnt=np.zeros((N,len(keys)),dtype=np.uint8); tot=0
    fac={c:np.zeros(N,dtype=np.uint8) for c in C}
    for g,F,L in gs:
        assert g.shape==(q,)*d and np.array_equal(np.sort(g.ravel()),np.arange(N)),"spanning"
        for ax in range(d):
            A=np.moveaxis(g,ax,0); x=A[1:]^A[:-1]; assert (idx[x]>=0).all(),"class"
            mn=np.minimum(A[1:],A[:-1]).ravel(); np.add.at(cnt,(mn,idx[x].ravel()),1); tot+=mn.size
            fac[F[ax]][A[0].ravel()]+=1; fac[L[ax]][A[-1].ravel()]+=1
        pot(g,lab)  # asserts (S)
        for Z in (F,L): assert rank2(Z)==d,"labels dependent"
    assert cnt.max()==1 and tot==len(C)*(q-1)*N//2,"cover"
    for c in C: assert (fac[c]==1).all(),"B"
    return tot
def rank2(v):
    b=[]
    for x in v:
        for y in b:x=min(x,x^y)
        if x:b.append(x)
    return len(b)
def pot(g,lab):
    d=g.ndim; P=np.zeros(g.shape,dtype=np.int64)
    for ax in range(d):
        sl=tuple(slice(None) if i<=ax else 0 for i in range(d))
        s=g[sl]; A=np.moveaxis(s,ax,0); c=lab[A[1:]^A[:-1]]
        cum=np.concatenate([np.zeros((1,)+c.shape[1:],dtype=np.int64),np.bitwise_xor.accumulate(c,axis=0)])
        cum=np.moveaxis(cum,0,ax)
        base=P[tuple(slice(None) if i<ax else 0 for i in range(d))]
        P[sl]=np.expand_dims(base,ax)^cum
    for ax in range(d):
        A=np.moveaxis(g,ax,0);Q=np.moveaxis(P,ax,0); assert np.array_equal(Q[1:]^Q[:-1],lab[A[1:]^A[:-1]]),"S"
    return P
def double(gs,C,k,d):
    q=2**k; tab=classtab(C,k,d); lab=np.zeros(q**d,dtype=np.int64)
    for x,c in tab.items(): lab[x]=c
    out=[]
    for g,F,L in gs:
        P=pot(g,lab)
        for which in (0,1):
            lb=F if which==0 else L
            rng=list(range(q-1,-1,-1))+list(range(q)) if which==0 else list(range(q))+list(range(q-1,-1,-1))
            H=g[np.ix_(*[rng]*d)]; sh=np.zeros((2*q,)*d,dtype=np.int64)
            for ax in range(d):
                on=np.zeros(2*q,dtype=np.int64); on[:q]=lb[ax]
                sh^=on.reshape([-1 if i==ax else 1 for i in range(d)])
            if which: sh^=P[np.ix_(*[rng]*d)]
            nl=L if which==0 else F
            out.append((H|(sh<<(k*d)),list(nl),list(nl)))
    return out
# field F_q
IRR={1:3,2:7,3:11,4:19,5:37,6:67}
def fmul(a,b,k):
    r=0
    while b:
        if b&1:r^=a
        a<<=1
        if a>>k&1:a^=IRR[k]
        b>>=1
    return r
def walecki(q):
    if q==2: return [[0,1]]
    return [[(i+((t+1)//2 if t%2 else -(t//2)))%q for t in range(q)] for i in range(q//2)]
class Part:  # partition of directions of F_q^d into bases (matroid union, augmenting paths)
    def __init__(s,k,d):
        s.k=k;s.d=d;q=2**k;s.q=q;s.M=[[fmul(a,b,k) for b in range(q)] for a in range(q)]; s.inv=[0]*q
        for a in range(1,q):
            for b in range(1,q):
                if s.M[a][b]==1:s.inv[a]=b
    def circuit(s,B,x): # B list of independent vectors; return None if x independent, else list of indices in the combination
        M=s.M;d=s.d;rows=[]
        for idx,b in enumerate(B): rows.append((list(b),{idx:1}))
        x=list(x);cx={}
        # reduced incremental elimination
        red=[]
        for v,c in rows:
            v=v[:];c=dict(c)
            for p,rv,rc in red:
                if v[p]:
                    f=v[p]
                    v=[a^M[f][b] for a,b in zip(v,rv)]
                    for t,z in rc.items(): c[t]=c.get(t,0)^M[f][z]
            p=next(i for i in range(d) if v[i]); f=s.inv[v[p]]
            red.append((p,[M[f][a] for a in v],{t:M[f][z] for t,z in c.items()}))
        for p,rv,rc in red:
            if x[p]:
                f=x[p]; x=[a^M[f][b] for a,b in zip(x,rv)]
                for t,z in rc.items(): cx[t]=cx.get(t,0)^M[f][z]
        if any(x): return None
        return [t for t,z in cx.items() if z]
    def run(s,E,m):
        sets=[[] for _ in range(m)]; aug=0
        for x in E:
            par={x:None};Q=[x];done=False
            for y in Q:
                order=sorted(range(m),key=lambda i:len(sets[i]))
                for i in order:
                    if y in sets[i]: continue
                    c=s.circuit(sets[i],y)
                    if c is None:
                        # augment
                        cur=y;tgt=i
                        while True:
                            src=next((j for j in range(m) if cur in sets[j]),None)
                            if src is not None: sets[src].remove(cur)
                            sets[tgt].append(cur)
                            if par[cur] is None: break
                            nxt=par[cur]; tgt=src; cur=nxt
                        done=True;break
                    for t in c:
                        z=sets[i][t]
                        if z not in par: par[z]=y;Q.append(z)
                if done:break
            assert done,"no partition"
            aug+=len(Q)>1
        for B in sets: assert len(B)==s.d and all(s.circuit(B[:i],B[i]) is None for i in range(s.d))
        assert sorted(v for B in sets for v in B)==sorted(E)
        return sets,aug
def full(k,d):
    q=2**k;N=q**d;a=0
    while d%2**(a+1)==0:a+=1
    e=d//2**a; S=(N-1)//(q-1); grids=[]
    # encoding of a point: level m (basis 1,z,z^2.. of F_q) block of d bits  -> x=sum over coords
    def enc(vec): # vec in F_q^d
        x=0
        for m in range(k):
            for i in range(d):
                if vec[i]>>m&1:x|=1<<(m*d+i)
        return x
    def norm(v):
        f=next(c for c in v if c); iv=next(b for b in range(1,q) if fmul(f,b,k)==1); return tuple(fmul(iv,c,k) for c in v)
    dirs={norm(v) for v in itertools.product(range(q),repeat=d) if any(v)}; assert len(dirs)==S
    used=set()
    if a:
        D=2**a
        assert q%(2*D)==0 and S%e==0
        gs=splitting(a);C=sorted(classes(a)); check_good(gs,C,a+1,D)
        for kk in range(a+1,k): gs=double(gs,C,kk,D); check_good(gs,C,kk+1,D)
        print(" copies for one special set",len(gs),"= 3^a q/2^(a+1):",len(gs)==3**a*q//2**(a+1))
        h=next(h for h in range(1,D,2) if (h*3**a*e-S)%D==0); print(" number h of special sets",h); assert h==1
        # embed: E_i coordinates i*D..i*D+D-1
        def emb(g,i):
            r=np.zeros_like(g)
            for m in range(k): r|=((g>>(m*D))&(2**D-1))<<(m*d+i*D)
            return r
        for j in range(len(gs)):
            g=np.zeros((),dtype=np.int64)
            for i in range(e): g=np.bitwise_xor.outer(g,emb(gs[j][0],i))
            grids.append(g)
        for i in range(e):
            for c in C: used.add(tuple([0]*(i*D)+[c>>t&1 for t in range(D)]+[0]*(d-(i+1)*D)))
        assert used<=dirs and len(used)==3**a*e
    rest=sorted(dirs-used);random.shuffle(rest); assert len(rest)%d==0
    if a==0:
        # Singer: F_{q^d}=F_2[x]/irreducible of degree kd with x primitive
        n=k*d
        def order_ok(P):
            x=1
            for t in range(1,N):
                x<<=1
                if x>>n&1:x^=P
                if x==1:return t==N-1
            return False
        if n==1: P=3
        else: P=next(P for P in range(2**n+1,2**(n+1),2) if order_ok(P))
        pw=[1]
        for t in range(1,N-1):
            x=pw[-1]<<1
            if x>>n&1:x^=P
            pw.append(x)
        sub=[0]+[pw[t*S] for t in range(q-1)]
        lg={v:t for t,v in enumerate(pw)}
        def mm(u,v): return 0 if not u or not v else pw[(lg[u]+lg[v])%(N-1)]
        assert all((u^v) in sub for u in sub for v in sub)
        bases=[[[mm(s,pw[j*d+i]) for s in sub] for i in range(d)] for j in range(S//d)];aug=0
    else:
        sets,aug=Part(k,d).run(rest,len(rest)//d)
        bases=[[[enc([fmul(t,c,k) for c in v]) for t in range(q)] for v in B] for B in sets]
    print(" bases",len(bases),"insertions that moved other directions",aug)
    for B in bases:
        for h in walecki(q):
            g=np.zeros((),dtype=np.int64)
            for L in B: g=np.bitwise_xor.outer(g,np.array([L[t] for t in h],dtype=np.int64))
            grids.append(g)
    return grids
def check_full(gs,q,d):
    N=q**d; seen=np.zeros((N,N),dtype=bool);tot=0
    for g in gs:
        assert g.shape==(q,)*d and np.array_equal(np.sort(g.ravel()),np.arange(N)),"spanning"
        for ax in range(d):
            A=np.moveaxis(g,ax,0);x=A[1:].ravel();y=A[:-1].ravel();lo=np.minimum(x,y);hi=np.maximum(x,y)
            assert not seen[lo,hi].any(),"dup"; seen[lo,hi]=True; tot+=lo.size
    assert int(seen.sum())==tot==N*(N-1)//2,"count"
if __name__=="__main__":
    k,d=int(sys.argv[1]),int(sys.argv[2]);q=2**k
    assert admissible(k,d)
    gs=full(k,d);check_full(gs,q,d);print("K_%d into %d copies of P_%d^%d: every edge once; number of copies as in the paper %s; RESULT PASS"%(q**d,len(gs),q,d,len(gs)==q*((q**d-1)//(q-1))//(2*d)),flush=True)
    b=list(gs);g=b[0].copy();f=g.reshape(-1);f[0],f[1]=f[1],f[0];b[0]=g
    try: check_full(b,q,d);print("control accepted: CONTROL FAILED")
    except AssertionError as x: print("control, two labels swapped, rejected:",x)
