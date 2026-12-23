# Section 6, last paragraph: the rotation of the base grid by 90 degrees permutes the grids of the part inside K_n x K_n; it extends to
# an automorphism of the whole design for none of the grids of the designs tested (order 12; order 8; the 16 designs of order 4).
# usage: python quarter_rotation.py
import itertools
import quarter_lib as R
def fs(g,n): return frozenset(frozenset((g[x][y],g[X][Y])) for x in range(n) for y in range(n) for X,Y in((x+1,y),(x,y+1)) if X<n and Y<n)
def test(name,n,G):
    D=[g for g in G if all(len({v//n for v in e})==2 and len({v%n for v in e})==2 for e in fs(g,n))]
    S={fs(g,n) for g in D}; A={fs(g,n) for g in G}; part=whole=trans=0
    for g in D:
        pi={g[x][y]:g[y][n-1-x] for x in range(n) for y in range(n)}
        img=lambda h:fs([[pi[v] for v in r] for r in h],n)
        part+=all(img(h) in S for h in D); whole+=all(img(h) in A for h in G)
        pi={g[x][y]:g[y][x] for x in range(n) for y in range(n)}; trans+=all(img(h) in S for h in D)
    print(name,'grids inside K_n x K_n:',len(D),'of',len(G),'; rotation preserves this part for',part,', the whole design for',whole,'; control, transposition instead of rotation preserves this part for',trans,flush=True)
def quarter(f):
    L=open(f).read().split('\n'); n=int(L[0]); r=R.Red(n)
    rows=[tuple(map(int,l.split())) for l in L[1:] if l.strip()]
    return n,r.design({(i//r.h,i%r.h):r.g(0,x[2],0,(x[0],0,x[1])) for i,x in enumerate(rows)})
for f in ('data/quarter_12.txt','data/quarter_8.txt'): test(f,*quarter(f))
r=R.Red(4); i=0
for P in itertools.permutations(range(4)):
    for J in itertools.product(range(4),repeat=4):
        Q={(c//2,c%2):r.g(0,J[c],0,(P[c],0,0)) for c in range(4)}
        if r.cond(Q)[0]: i+=1; test('order 4, labelling %d:'%i,4,r.design(Q))
