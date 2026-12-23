# Proposition 5.3 for small q: q = 3, all pairs of product grids and the graph left over; q = 5, all functions that count the ends.
# The proof in the paper is by hand and covers all q; this is a test of it.
# usage: python four_directions.py
import itertools
import networkx as nx
import numpy as np
from collections import Counter
def ge(n,m=None):
    m=m or n
    return [((x,y),(x+1,y)) for x in range(n-1) for y in range(m)]+[((x,y),(x,y+1)) for x in range(n) for y in range(m-1)]
print('== q=3, all pairs of product grids')
def prods(q,X,Y):
    out=[]
    P=[h for h in itertools.permutations(range(q)) if h[0]<h[-1]]
    for h in P:
        for k in P:
            out.append(frozenset(frozenset((((h[u[0]]*X[0]+k[u[1]]*Y[0])%q,(h[u[0]]*X[1]+k[u[1]]*Y[1])%q),((h[v[0]]*X[0]+k[v[1]]*Y[0])%q,(h[v[0]]*X[1]+k[v[1]]*Y[1])%q))) for u,v in ge(q)))
    return out
dirs=[(1,0),(0,1),(1,1),(1,2)]
al=[g for X,Y in itertools.combinations(dirs,2) for g in prods(3,X,Y)]
pts=list(itertools.product(range(3),repeat=2)); K=frozenset(frozenset(e) for e in itertools.combinations(pts,2))
G3=nx.Graph(ge(3)); pairs=0; good=0; sizes=Counter()
for a,b in itertools.combinations(al,2):
    if a&b: continue
    pairs+=1; r=K-a-b; H=nx.Graph([tuple(e) for e in r]); sizes[tuple(sorted(dict(H.degree()).values()))]+=1
    good+=H.number_of_nodes()==9 and nx.is_isomorphic(H,G3)
print(' products',len(al),'disjoint pairs',pairs,'leftover a grid:',good,'leftover degree lists',dict(sizes))
one=0
for a in al:
    r=K-a
    ss=[s for s in al if s<=r]; one+=len(ss)>0
print(' control: products with a disjoint product partner',one)
print('== q=5, all end-count functions')
q=5; F=[g for g in itertools.product(range(3),repeat=q) if sum(g)==q-1]
P=[(x,y) for x in range(q) for y in range(q)]
for D4 in ([(1,0),(0,1),(1,1),(1,4)],):
    T=[np.array([[g[(d[0]*y-d[1]*x)%q] for x,y in P] for g in F],dtype=np.int8) for d in D4]
    AB=(T[0][:,None,:]+T[1][None]).reshape(-1,25); CD=(T[2][:,None,:]+T[3][None]).reshape(-1,25)
    hit=0; ctrl=0; mod=set(); tot=0
    for a in AB:
        s=a+CD; tot+=len(s); d=4-s.astype(int); sq=(d*d).sum(1); mod|=set((sq%q).tolist())
        hit+=int((((s==2).sum(1)==4)&((s==3).sum(1)==4*(q-2))&((s==4).sum(1)==(q-2)**2)).sum()); ctrl+=int((sq==32).sum())
    print(' functions per direction',len(F),'quadruples',tot,'grid degree list:',hit,'| sum of squares mod q:',mod,'(grid needs',(4*q+8)%q,') control: quadruples with sum of squares 32:',ctrl)
