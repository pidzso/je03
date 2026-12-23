# Theorem C, d = 2 (Section 5.3): writes the grid design of order n = 2^k, k = 2, ..., 6: the splitting of Figure 2, doubled, and
# products of Hamilton paths for the other directions. File format: line 1 = "n", then one grid per line, its labels row by row.
# usage: python build_grid_power_of_two.py k FILE
import sys
k=int(sys.argv[1]); n=2**k
def f(l): return [[(l[4*i+j]>>2,l[4*i+j]&3) for j in range(4)] for i in range(4)]
base=[f(l) for l in ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[4,1,13,7,6,3,15,5,9,12,0,10,11,14,2,8],[5,0,3,9,13,8,11,1,2,7,4,14,10,15,12,6])]
def cls(p,r):
    a=p[0]^r[0]; b=p[1]^r[1]
    if a and not b: return (1,0)
    if b and not a: return (0,1)
    assert a==b and a; return (1,1)
def sides(g): # left, top, right, bottom
    return [[r[0] for r in g],g[0],[r[-1] for r in g],g[-1]]
# colour the 12 base sides with three colours, each colour class a partition of the 16 points
S=[s for g in base for s in sides(g)]
cols=[(1,0),(0,1),(1,1)]
def colour(i,used,out):
    if i==len(S): return out
    for c in cols:
        if not (used[c]&set(S[i])):
            u=dict(used); u[c]=used[c]|set(S[i]); r=colour(i+1,u,out+[c])
            if r: return r
C=colour(0,{c:set() for c in cols},[])
D=[(g,C[4*i:4*i+4]) for i,g in enumerate(base)]
q=4
while q<n:
    E=[]
    for g,(L,T,R,B) in D:
        pot={}; 
        for i in range(q):
            for j in range(q):
                v=g[i][j]
                if i==j==0: pot[v]=(0,0); continue
                ps=[]
                if j: c=cls(v,g[i][j-1]); w=pot[g[i][j-1]]; ps.append((w[0]^c[0],w[1]^c[1]))
                if i: c=cls(v,g[i-1][j]); w=pot[g[i-1][j]]; ps.append((w[0]^c[0],w[1]^c[1]))
                assert len(set(ps))==1; pot[v]=ps[0]
        def lift(v,s): return (v[0]+q*s[0],v[1]+q*s[1])
        def big(order,H,K,sh):
            o=order+order[::-1]; return [[ (lambda v,s,t: lift(v,((s[0]^t[0]^(pot[v][0]*sh)),(s[1]^t[1]^(pot[v][1]*sh)))))(g[o[i]][o[j]],H if j>=q else (0,0),K if i>=q else (0,0)) for j in range(2*q)] for i in range(2*q)]
        E.append((big(list(range(q))[::-1],L,T,0),(R,B,R,B)))
        E.append((big(list(range(q)),R,B,1),(L,T,L,T)))
    D=E; q*=2
grids=[[p[0]*n+p[1] for r in g for p in r] for g,_ in D]
# field GF(n), slopes other than 0, infinity, 1; class of slope m: lines y=m x+c
poly={2:7,3:11,4:19,5:37,6:67}[k]
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1
        if a&n: a^=poly
        b>>=1
    return r
zz=[]
for i in range(n//2):
    p=[i]
    for t in range(1,n): p.append((p[-1]+(t if t%2 else -t))%n)
    zz.append(p)
sl=list(range(2,n)); M=[[mul(a,b) for b in range(n)] for a in range(n)]
for a in range(0,n-2,2):
    m1,m2=sl[a],sl[a+1]
    # point with coordinates (u,w): u*(1,m1)+w*(1,m2)
    for z in zz: grids.append([(u^w)*n+(M[m1][u]^M[m2][w]) for u in z for w in z])
with open(sys.argv[2],'w',newline='\n') as h:
    h.write('%d\n'%n)
    for g in grids: h.write(' '.join(map(str,g))+'\n')
print('written',sys.argv[2],'order',n,'grids',len(grids),'of them from the doubled splitting',len(D))
