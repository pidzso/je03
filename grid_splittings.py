# Lemma 5.1 and Proposition 5.2: the inductive step of Proposition 5.2 (tensor_step) and the doubling of Lemma 5.1 (double), as
# printed. For a = 0, 1, 2 it checks that the splitting of L_{C_a}(2^(a+1)) is good: every edge once, (S) and (F); then the doublings.
# Module of grid_powers.py. usage: python grid_splittings.py
import numpy as np, itertools
def tens(k,K):              # e_K in F_2^(2^a) as int, last factor least significant; e_1=(1,0), e_2=(0,1), e_0=(1,1)
    vec=[1]
    for x in K: vec=[p&q for p in vec for q in {1:(1,0),2:(0,1),0:(1,1)}[x%3]]
    return sum(b<<i for i,b in enumerate(vec))
def spread(v,rows,d,e):     # v in U(x)W, W=F_2^d  ->  v (x) e in U(x)W(x)F_2^2, e a pair
    out=np.zeros_like(v)
    for r in range(rows):
        for w in range(d):
            b=(v>>(r*d+w))&1
            for z in (0,1):
                if e[z]: out|=b<<(r*2*d+2*w+z)
    return out
EV={1:(1,0),2:(0,1),0:(1,1)}
def cls(x,d,rows):          # x = u(x)c -> c, or -1
    c=0;ok=True;m=(1<<d)-1
    rs=[(x>>(r*d))&m for r in range(rows)]
    nz={y for y in rs if y}
    return nz.pop() if len(nz)==1 else -1
def gfun(A,d,rows):         # g along the copy, 0 at the corner; also checks path independence = (S)
    D=A.ndim;C=[]
    for ax in range(D):
        df=np.take(A,range(1,A.shape[ax]),ax)^np.take(A,range(A.shape[ax]-1),ax)
        t={int(x):cls(int(x),d,rows) for x in np.unique(df)}; assert -1 not in t.values()
        C.append(np.vectorize(t.get)(df))
    g=np.zeros_like(A)
    for ax in range(D):
        sh=[1]*D
        # cumulative along ax at index 0 of later axes
        idx=tuple([slice(None)]*(ax+1)+[slice(0,1)]*(D-ax-1))
        c=C[ax][idx]; cum=np.bitwise_xor.accumulate(np.concatenate([np.zeros_like(np.take(c,[0],ax)),c],ax),ax)
        g=g^cum
    ok=all((np.take(g,range(1,A.shape[ax]),ax)^np.take(g,range(A.shape[ax]-1),ax)==C[ax]).all() for ax in range(D))
    return g,ok
def fold(coords,first,q):   # positions 0..2q-1 -> (layer, half)
    p=np.arange(2*q)
    return (np.where(p<q,q-1-p,p-q),p>=q) if first else (np.where(p<q,p,2*q-1-p),p>=q)
def tensor_step(S,d,rows,q,broken=False):
    out=[]
    for A,F,L in S:                       # array, first labels, last labels
        g,ok=gfun(A,d,rows); assert ok
        for i in (0,1,2):
            ep,em=EV[(i+1)%3],EV[(i-1)%3]
            ey=[f for f in (F if broken else L)]
            lab=[spread(np.int64(c),1,d,em) for c in ey]+[spread(np.int64(c),1,d,ep) for c in F]
            opp=[spread(np.int64(c),1,d,em) for c in (L if broken else F)]+[spread(np.int64(c),1,d,ep) for c in L]
            fi=[broken]*d+[True]*d
            lay=[];hal=[]
            for t in range(2*d):
                l,h=fold(None,fi[t],q); sh=[1]*(2*d); sh[t]=2*q
                lay.append(l.reshape(sh)); hal.append(np.where(h,int(lab[t]),0).reshape(sh))
            full=(2*q,)*(2*d)
            y=np.broadcast_to(A[tuple(np.broadcast_arrays(*lay[:d]))] if d>1 else A[lay[0]],full)
            z=np.broadcast_to(A[tuple(np.broadcast_arrays(*lay[d:]))] if d>1 else A[lay[1]],full)
            gy=np.broadcast_to(g[tuple(np.broadcast_arrays(*lay[:d]))] if d>1 else g[lay[0]],full)
            s=spread(gy,1,d,ep)
            for x in hal: s=s^x
            out.append((spread(y,rows,d,ep)^spread(z,rows,d,em)|(s<<(rows*2*d)),[int(c) for c in opp],[int(c) for c in opp]))
    return out
def double(S,d,rows,q):
    out=[]
    for A,F,L in S:
        g,ok=gfun(A,d,rows); assert ok
        for first in (True,False):
            lab=F if first else L; opp=L if first else F; lay=[];hal=[]
            for t in range(d):
                l,h=fold(None,first,q); sh=[1]*d; sh[t]=2*q
                lay.append(l.reshape(sh)); hal.append(np.where(h,lab[t],0).reshape(sh))
            ix=tuple(np.broadcast_arrays(*lay)); s=np.zeros((2*q,)*d,dtype=np.int64) if first else g[ix].copy()
            for x in hal: s=s^x
            out.append((A[ix]|(s<<(rows*d)),list(opp),list(opp)))
    return out
def rank(v):
    v=list(v);r=0
    while v:
        p=v.pop()
        if p: r+=1; hb=p.bit_length()-1; v=[x^p if x>>hb&1 else x for x in v]
    return r
def edges(A):
    E=[]
    for ax in range(A.ndim):
        a=np.take(A,range(1,A.shape[ax]),ax).ravel();b=np.take(A,range(A.shape[ax]-1),ax).ravel()
        E.append(np.minimum(a,b)<<32|np.maximum(a,b))
    return np.sort(np.concatenate(E))
def check(S,C,d,rows,q):
    N=q**d; r=[]
    r.append(all(A.shape==(q,)*d and len(np.unique(A))==N and A.max()<N for A,_,_ in S))       # spanning
    E=np.concatenate([edges(A) for A,_,_ in S])
    r.append(len(np.unique(E))==len(E)==len(C)*(q-1)*N//2)                                     # disjoint, right number
    r.append(all(set(cls(int(x),d,rows) for x in np.unique((e>>32)^(e&0xffffffff)))<=set(C) for e in [E]))
    r.append(all(gfun(A,d,rows)[1] for A,_,_ in S))                                            # (S)
    cnt={c:np.zeros(N,int) for c in C}
    for A,F,L in S:
        for t in range(d):
            np.add.at(cnt[F[t]],np.take(A,0,t).ravel(),1); np.add.at(cnt[L[t]],np.take(A,q-1,t).ravel(),1)
    r.append(all((x==1).all() for x in cnt.values()) and all(rank(F)==rank(L)==d for _,F,L in S))  # (F)
    return r
def start(): return [(np.array([0,1],dtype=np.int64),[1],[1])]    # a = 0: one edge
def classes(a): return [tens(a,K) for K in itertools.product(range(3),repeat=a)]
def splitting(a):                              # good splitting of L_{C_a}(2^(a+1)), d = 2^a
    S=start()
    for b in range(a): S=tensor_step(S,2**b,b+1,2**(b+1))
    return S
if __name__=="__main__":
    bad=False; print("checks: spanning; edges once and right number; classes; (S); (F)")
    S=start()
    for a in range(0,3):
        d=2**a;q=2**(a+1); C=[tens(a,K) for K in itertools.product(range(3),repeat=a)]
        r=check(S,C,d,a+1,q)
        print('a',a,'q',q,'copies',len(S),'checks',r,flush=True); bad|=not all(r)
        D=S
        for j in range(1 if a==2 else 3 if a==1 else 0):
            D=double(D,d,a+1+j,q<<j); r=check(D,C,d,a+2+j,q<<(j+1)); print('  doubled to q',q<<(j+1),r,flush=True); bad|=not all(r)
        if a<2:
            b=tensor_step(S,d,a+1,q,True); C2=[tens(a+1,K) for K in itertools.product(range(3),repeat=a+1)]
            try: rb=check(b,C2,2*d,a+2,2*q)
            except Exception as x: rb=repr(x)
            print('  control (first facets on both sides), must fail:',rb); bad|=(rb==[True]*5)
            S=tensor_step(S,d,a+1,q)
    print('RESULT','FAIL' if bad else 'PASS')
