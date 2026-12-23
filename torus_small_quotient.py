# Proposition 7.4 with the assignment printed in the paper. (1) for all pairs k <= r <= 59, r >= 7, k = 1 mod 4: every class is used
# exactly once (counted on the names of the classes); (2) 17 designs built and checked edge by edge.
# usage: python torus_small_quotient.py
import numpy as np, time
from collections import Counter
def assign(k,r):
    s=(k-1)//2;h=(r-1)//2; B=[];X=lambda a:('x',a);Y=lambda b:('y',b); um={(i,X(a)) for i in range(s) for a in range(h)}|{(i,Y(b)) for i in range(s) for b in range(h)}
    px=set(range(h));py=set(range(h)); fr=[]
    for i in range(s):
        if i<s//2: B+= [('D3',i,X(i),Y(i+1)),('D2',i,Y(i),X(i))]; um-={(i,X(i)),(i,Y(i))}; py-={i+1}; fr+=[(i,i+1),(i,i)]
        else:
            a=next(a for a in range(s//2,h) if a!=i)
            B+= [('D3',i,Y(i),X(i)),('D2',i,X(a),Y(i))]; um-={(i,Y(i)),(i,X(a))}; px-={i}; fr+=[(i,i),(a,i)]
    assert len(px)==len(py) and 0 in px and 0 in py and len(set(fr))==2*s
    for a,b in zip(sorted(px),sorted(py)):
        i=s//2 if a==0 else 0
        assert (a==0)==(b==0) and (i,X(a)) in um and (i,Y(b)) in um
        um-={(i,X(a)),(i,Y(b))}; B.append(('B3',i,X(a),Y(b)))
    for i in range(s):
        xs=sorted(g for j,g in um if j==i and g[0]=='x');ys=sorted(g for j,g in um if j==i and g[0]=='y'); assert len(xs)==len(ys)
        B+=[('B2',i,x,y) for x,y in zip(xs,ys)]
        for a in range(h):
            for b in range(h): B.append(('B3' if i==0 and (a,b) not in fr else 'B2',i,('+',a,b),('-',a,b)))
    return B
def uses(b):
    t,i,g1,g2=b
    if t[0]=='B': return [(i,g1),(i,g2)]+([g1,g2] if t=='B3' else [])
    a,c=(g1[1],g2[1]) if g1[0]=='x' else (g2[1],g1[1])
    return [(i,g1),('+',a,c),('-',a,c)]+([i,g2] if t=='D3' else [])
def full(k,r):
    s=(k-1)//2;h=(r-1)//2; ax=[('x',a) for a in range(h)]+[('y',a) for a in range(h)]+[(e,a,b) for e in '+-' for a in range(h) for b in range(h)]
    return set(ax)|set(range(s))|{(i,g) for i in range(s) for g in ax}
def pm(L,sg): p=[1]*((L+sg)//2)+[-1]*((L-sg)//2); return np.array([p,[-x for x in p]])
def U(L): return np.array([(1,0,-1),(1,0,-1),(-1,1,0)]+[(0,1,-1),(0,-1,1)]*((L-3)//2)).T
def O(L): return np.array([(0,1,-1),(1,-1,0),(-1,0,1)]+[(0,1,-1),(0,-1,1)]*((L-3)//2)).T
def wal(n):
    m=n-1; out=[]
    for i in range(m//2):
        p=[i]
        for j in range(1,m//2+1): p+= [(i+j)%m,(i-j)%m]
        out.append(np.array(p[:m]+[m]))
    return out
def build(k,r):
    E=wal(k);H=wal(r)
    for t,i,g1,g2 in assign(k,r):
        a=next((g[1] for g in (g1,g2) if g[0]!='y'));b=next((g[-1] for g in (g1,g2) if g[0]!='x'))
        vec=lambda g:np.array({'x':(0,1,0),'y':(0,0,1),'+':(0,1,1),'-':(0,1,-1)}[g[0]])
        e=np.array((1,0,0));v1,v2=vec(g1),vec(g2)
        T,x,y,ot,ox,al,be={'B2':lambda:(e,v1,v2,k,r,pm(r,1),pm(r,k)),'B3':lambda:(e,v1,v2,k,r,U(r),O(r)),
            'D2':lambda:(v1,e,v2,r,k,pm(k,1),pm(r,r)),'D3':lambda:(v1,e,v2,r,k,U(k),O(r))}[t]()
        for l in range(len(al)):
            X=np.arange(k*r);Yy=np.arange(r)
            sa=np.concatenate([[0],np.cumsum(np.tile(al[l],ot))])[:k*r]; sb=np.concatenate([[0],np.cumsum(be[l])])[:r]
            P=X[:,None,None]*x+Yy[None,:,None]*y+(sa[:,None,None]+sb[None,:,None])*T
            yield (E[i][P[...,0]%k]*r+H[a][P[...,1]%r])*r+H[b][P[...,2]%r]
def verify(N,cs,shape):
    seen=np.zeros(N*N,bool);n=0
    for A in cs:
        if A.shape!=shape or len(np.unique(A))!=N: return False
        for ax in (0,1):
            B=np.roll(A,1,ax); e=(np.minimum(A,B).astype(np.int64)*N+np.maximum(A,B)).ravel()
            if seen[e].any() or len(np.unique(e))!=N: return False
            seen[e]=True;n+=N
    return n==N*(N-1)//2
bad=0;n=0
for r in range(7,60,2):
    for k in range(5,r+1,4):
        C=Counter(u for b in assign(k,r) for u in uses(b)); ok=set(C)==full(k,r) and max(C.values())==1; n+=1; bad+=not ok
print('pairs (k,r) with every class used once:',n-bad,'of',n,flush=True); inst=0
B=assign(9,9);B[0]=(B[0][0],1)+B[0][2:];C=Counter(u for b in B for u in uses(b));print('control, one block with a wrong cycle E_i, accepted:',set(C)==full(9,9) and max(C.values())==1)
for k,r in [(5,7),(5,9),(5,11),(5,13),(5,21),(5,31),(9,9),(9,11),(9,13),(9,21),(13,13),(13,15),(13,17),(17,17),(17,19),(21,21),(21,23)]:
    t=time.time();ok=verify(k*r*r,build(k,r),(k*r,r)); bad+=not ok; inst+=1; print('k',k,'r',r,'tori',(k*r*r-1)//4,'VALID' if ok else 'INVALID','%.1fs'%(time.time()-t),flush=True)
cs=list(build(5,7)); c=cs[0].copy(); c[0,0],c[0,1]=cs[0][0,1],cs[0][0,0]; print('control, swapped labels, accepted:',verify(245,[c]+cs[1:],(35,7)))
print('instances',inst,'RESULT','FAIL' if bad else 'PASS')
