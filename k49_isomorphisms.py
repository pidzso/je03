"""Theorem A, Proposition 3.1: develops the two base grids of Figure 1, verifies the three grid designs of order 7, and tests, for each
pair of designs, all 14*8 = 112 candidate maps. The automorphisms of the grid are found by backtracking. Integers only.
usage: python k49_isomorphisms.py"""
import itertools
from collections import Counter
N=7; V=49
def adj():
    return [(N*r+c,N*r2+c2) for r in range(N) for c in range(N) for r2,c2 in ((r+1,c),(r,c+1)) if r2<N and c2<N]
CELLE=adj(); assert len(CELLE)==84
def edges(g): return frozenset(frozenset((g[a],g[b])) for a,b in CELLE)
def why(design):
    if len(design)!=14: return 'not 14 grids'
    c=Counter()
    for g in design:
        if sorted(g)!=list(range(V)): return 'grid does not span'
        e=edges(g)
        if len(e)!=84: return 'not 84 edges'
        c.update(e)
    want={frozenset(p) for p in itertools.combinations(range(V),2)}
    if set(c)!=want: return 'edges missing: %d'%len(want-set(c))
    if set(c.values())!={1}: return 'repeated edge'
    return 'OK'
def develop(bases): return [[7*(v//7)+(v%7+t)%7 for v in b] for b in bases for t in range(7)]
A=[38,30,5,7,15,19,48, 23,35,28,14,34,17,13, 1,21,0,29,40,11,10, 39,4,36,3,9,42,12, 2,27,26,37,18,8,44, 33,22,31,24,46,20,45, 6,25,41,32,16,47,43]
B=[25,44,37,36,41,13,33, 11,21,42,40,20,5,8, 27,9,22,46,35,10,32, 12,39,47,2,45,29,31, 38,14,1,43,28,48,34, 15,26,17,3,7,30,24, 23,16,6,4,0,19,18]
print('grids A and B of Figure 1 developed:',why(develop([A,B])))
def load(f):
    x=list(map(int,open(f).read().split())); assert x.pop(0)==7 and len(x)==14*49,(f,len(x)); return [x[49*i:49*i+49] for i in range(14)]
D=[load('data/k49_design_%s.txt'%s) for s in '123']
for i,d in enumerate(D): print('design',i+1,why(d))
fam=lambda d:frozenset(edges(g) for g in d)
print('file 1 = developed printed design (as sets of edge sets):',fam(D[0])==fam(develop([A,B])))
# controls for why()
bad=[list(g) for g in D[0]]; bad[3][0],bad[3][1]=bad[3][1],bad[3][0]; print('control swap two entries:',why(bad))
bad=[list(g) for g in D[0]]; bad[5]=list(bad[4]); print('control repeat a grid:',why(bad))
bad=develop([A,A]); print('control A twice:',why(bad))
# Aut(P7xP7) by own search: map corner+neighbours, extend by backtracking
nb=[set() for _ in range(V)]
for a,b in CELLE: nb[a].add(b); nb[b].add(a)
def isos():
    out=[]; order=[]; seen={0}; q=[0]
    while q:
        u=q.pop(0); order.append(u)
        for w in sorted(nb[u]):
            if w not in seen: seen.add(w); q.append(w)
    def rec(k,m,used):
        if k==V: out.append([m[i] for i in range(V)]); return
        u=order[k]; prev=[m[w] for w in nb[u] if w in m]
        cand=set(range(V)) if not prev else set.intersection(*(nb[p] for p in prev))
        for x in sorted(cand-used):
            if len(nb[x])!=len(nb[u]): continue
            m[u]=x; rec(k+1,m,used|{x}); del m[u]
    rec(0,{},frozenset()); return out
AUT=isos(); print('|Aut(P7xP7)| =',len(AUT))
print('automorphisms reversing a grid edge:',sum(any(s[a]==b and s[b]==a for a,b in CELLE) for s in AUT))
# every isomorphism D->E sends grid 0 of D to one of 14 grids of E by one of |Aut| maps: test all
def isom(D1,D2):
    F2=fam(D2); g=D1[0]; res=[]; tried=0
    for h in D2:
        for s in AUT:
            tried+=1; f=[0]*V
            for c in range(V): f[g[c]]=h[s[c]]
            if all(frozenset(frozenset(f[x] for x in e) for e in edges(k)) in F2 for k in D1): res.append(tuple(f))
    return res,tried
def order(f):
    k=1; x=f
    while x!=tuple(range(V)): x=tuple(f[i] for i in x); k+=1
    return k
for i in range(3):
    r,t=isom(D[i],D[i]); T=tuple(7*(v//7)+(v%7+1)%7 for v in range(V))
    print('Aut(design %d): size %d of %d candidates, orders %s, translation in it %s, fixed points of nonidentity %s'%(i+1,len(r),t,sorted(order(f) for f in r),T in r,sorted({sum(f[x]==x for x in range(V)) for f in r if order(f)>1})))
for i,j in ((0,1),(0,2),(1,2)):
    r,t=isom(D[i],D[j]); print('isomorphisms design %d -> %d: %d of %d candidates'%(i+1,j+1,len(r),t))
# control: relabelled, reordered and transposed copy must be found isomorphic
import random
rnd=random.Random(5); p=list(range(V)); rnd.shuffle(p)
E=[[p[g[s]] for s in rnd.choice(AUT)] for g in D[0]]; rnd.shuffle(E)
r,t=isom(D[0],E); print('control relabelled copy: valid',why(E),'isomorphisms',len(r),'includes relabelling',tuple(p) in r)
