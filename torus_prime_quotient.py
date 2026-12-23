# Proposition 7.5: builds the (m,mp)-torus design, p = 4q+1 >= 13 prime, m odd with m < p or with p dividing neither m nor m-1, (m,p) != (3,17), and writes it to a file.
# File format: line 1 = "m mp", then one torus per line, its labels row by row.
# usage: python torus_prime_quotient.py all FOLDER       19 pairs, one file torus_m_mp.txt each
import sys
R4=[(1,-4,3),(2,-3,1),(3,1,-4),(4,-2,-2),(-1,4,-3),(-2,3,-1),(-3,-1,4),(-4,2,2)]
R5=[(-5,1,4),(-4,-1,5),(-3,2,1),(-2,4,-2),(-1,5,-4),(1,-4,3),(2,3,-5),(3,-5,2),(4,-3,-1),(5,-2,-3)]
EX29=(1,((6,7),),5,(5,9)); EX41=(1,((5,8),(7,9)),6)   # the sets of Lemma 7.6 for p=29, 41
def ext(R,m): return [list(r)+[r[0],-r[0]]*((m-len(r))//2) for r in R]
def cyc(a,b,c): return [(a,b,c),(b,c,a),(c,a,b)]
def pmc(c,a,b): return [tuple(c*x for x in r) for r in cyc(a,b,-a-b)+cyc(-a,-b,a+b)]
def term(p,m):
    # m elements of H = 4th powers with sum 0 (dynamic programming), or None
    H=sorted({pow(x,4,p) for x in range(1,p)}); L=[{0:()}]
    for _ in range(m):
        D={}
        for v,t in L[-1].items():
            for h in H: D.setdefault((v+h)%p,t+(h,))
        L.append(D)
    return L[m].get(0)
def families(p,m):
    # rows of S (2q), Xe (q+1), Xpm (q); m columns each
    q=(p-1)//4; t=term(p,m)
    if t:
        QR=sorted({x*x%p for x in range(1,p)}); H=sorted({pow(x,4,p) for x in range(1,p)}); nu=next(x for x in range(2,p) if x not in QR)
        S=ext([(9*x%p,16*x%p,-25*x%p) for x in QR],m); X=[[nu*h*g%p for g in t] for h in H]
        return S,[[0]*m]+X,X
    if (m,p)==(3,29): d=EX29
    elif (m,p)==(3,41): d=EX41
    else: raise SystemExit("no construction")
    S=[tuple(d[0]*x for x in r) for r in R4]
    for a,b in d[1]: S+=pmc(1,a,b)
    if p==29: return S,[tuple(d[2]*x for x in r) for r in R4],[(0,0,0)]+pmc(1,*d[3])
    X=[tuple(d[2]*x for x in r) for r in R5]; return S,[(0,0,0)]+X,X
def check(R,s,m,p):
    A={r[0]%p for r in R}
    return len(R)==s==len(A) and all(len(r)==m and sum(r)%p==0 for r in R) and all({r[c]%p for r in R}==A for c in range(m))
def walecki(n):
    h=(n-1)//2; out=[]
    for i in range(h):
        z=[0]
        for j in range(1,h+1): z+=[j,-j]
        z=z[:2*h]; out.append([n-1]+[(x+i)%(2*h) for x in z])
    return out
def yrows(C,m,p):
    C=sorted(C); R=[]; assert len(C)>1
    if 0 in C: C.remove(0); c=C.pop(); R+=[[c]+[0]*(m-1),[0]+[c]*(m-1)]
    R+=[[c]*m for c in C]; assert all(sum(r)%p for r in R); return R
def design(m,p):
    q=(p-1)//4; h=(m-1)//2; n=m*p; W=walecki(m); copies=[]
    def add(i,j,xs,ys):
        a=[0]*(m*n); E=W[i]; H=W[j]; px=(0,0,0)
        for X in range(m):
            u,v,w=px
            for Y in range(n):
                a[X*n+Y]=(E[u%m]*m+H[v%m])*p+w%p; s=ys[Y%len(ys)]; u+=s[0]; v+=s[1]; w+=s[2]
            s=xs[X]; px=(px[0]+s[0],px[1]+s[1],px[2]+s[2])
        copies.append(a)
    def pair(gx,XR,gy,YR,i=0,j=0):
        assert len(XR)==len(YR)
        for xr,yr in zip(XR,YR): add(i,j,[gx+(c,) for c in xr],[gy+(c,) for c in yr])
    S,Xe,Xp=families(p,m); st={r[0]%p for r in S}; assert check(S,2*q,m,p) and check(Xe,q+1,m,p) and check(Xp,q,m,p)
    C=set(range(p))-st; xe={r[0]%p for r in Xe}; xp={r[0]%p for r in Xp}; assert xe<=C and xp<=C
    # phase 1: Y rows (u_l(y), g), X rows (o_l(x), s_g(x))
    U=[[t[y] if y<3 else (t[3] if y%2 else t[4]) for y in range(p)] for t in ((1,1,-1,0,0),(0,0,1,1,-1),(-1,-1,0,-1,1))]
    O=[[t[x] if x<3 else (t[3] if x%2 else t[4]) for x in range(m)] for t in ((0,1,-1,0,0),(1,-1,0,1,-1),(-1,0,1,-1,1))]
    for g in range(1,2*q+1):
        for l in range(3): add(0,0,[(1,O[l][x],S[g-1][x]) for x in range(m)],[(0,U[l][y],g) for y in range(p)])
    # phase 2, frame (0,0)
    e,f,ep,em=(1,0),(0,1),(1,1),(1,-1)
    Ye=yrows(C-xe,m,p); Yp=yrows(C-xp,m,p)
    pair(e,Xe,ep,Yp); pair(ep,Xp,em,Yp[:q]); pair(f,[[0]*m],em,Yp[q:]); pair(em,Xp,e,Ye)
    full=[[u*t%p for t in [1,1,-2]+[1,-1]*((m-3)//2)] for u in range(p)]
    for i in range(h):
        for j in range(h):
            if (i,j)!=(0,0): pair(ep,full,em,yrows(range(p),m,p),i,j)
        if i>0: pair(e,full,f,yrows(range(p),m,p),i,i)
    return copies
if __name__=="__main__":
    def write(m,p,fn):
        C=design(m,p); assert len(C)==(m*m*p-1)//4
        with open(fn,'w',newline='\n') as fo:
            fo.write("%d %d\n"%(m,m*p))
            for a in C: fo.write(' '.join(map(str,a))+'\n')
        print("written",fn,"(%d,%d)"%(m,p),len(C),"tori",flush=True)
    assert sys.argv[1]=='all'
    for m,p in ((3,13),(5,13),(7,13),(9,13),(11,13),(5,17),(7,17),(3,29),(3,37),(3,41),(5,29),(3,53),(3,61),(3,73),(7,29),(3,89),(17,13),(3,97),(3,101)): write(m,p,sys.argv[2]+'/torus_%d_%d.txt'%(m,m*p))
