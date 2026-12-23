# Second program for Proposition 3.1, and the edge-reversal step of the proof of Theorem 3.2. The eight automorphisms of the grid are
# written down as maps of the cells; networkx confirms them for n <= 8. Shares with k49_isomorphisms.py only the loop of the function order.
# usage: python k49_isomorphisms_second.py
import itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from collections import Counter
def ge(n,m=None):
    m=m or n
    return [((x,y),(x+1,y)) for x in range(n-1) for y in range(m)]+[((x,y),(x,y+1)) for x in range(n) for y in range(m-1)]
def d4(n):
    k=n-1
    return [lambda x,y:(x,y),lambda x,y:(k-x,y),lambda x,y:(x,k-y),lambda x,y:(k-x,k-y),
            lambda x,y:(y,x),lambda x,y:(k-y,k-x),lambda x,y:(y,k-x),lambda x,y:(k-y,x)]
NAMES=['id','refl-x','refl-y','rot180','diag','antidiag','rot90','rot270']
print('== Theorem 3.2: automorphisms of P_n [] P_n and edge reversal')
for n in range(2,9):
    G=nx.Graph(ge(n)); A=[a for a in GraphMatcher(G,G).isomorphisms_iter()]
    rev=sum(any(a[u]==v and a[v]==u for u,v in ge(n)) for a in A)
    print(' n',n,'|Aut|',len(A),'automorphisms reversing an edge',rev)
bad={}
for n in range(2,60):
    bad[n]=[NAMES[i] for i,f in enumerate(d4(n)) if any(f(*u)==v and f(*v)==u for u,v in ge(n))]
print(' n=2..59, odd n with a reversal:',[n for n in bad if n%2 and bad[n]],' even n patterns:',Counter(tuple(b) for n,b in bad.items() if n%2==0))
def load(f,n):
    t=[int(w) for w in open(f).read().replace(',',' ').split()]
    if len(t)%(n*n)==1: t=t[1:]   # leading count line
    assert len(t)%(n*n)==0,(f,len(t))
    return [ {(i//n,i%n):t[k+i] for i in range(n*n)} for k in range(0,len(t),n*n)]
def es(L,n): return frozenset(frozenset((L[u],L[v])) for u,v in ge(n))
def valid(D,n):
    c=Counter(e for L in D for e in es(L,n))
    return len(D)==n*(n+1)//4 and all(sorted(L.values())==list(range(n*n)) for L in D) and len(c)==n*n*(n*n-1)//2 and set(c.values())=={1} and all(len(e)==2 for e in c)
def isos(D,E,n):
    L=D[0]; S=set(es(M,n) for M in E); DE=[es(M,n) for M in D]; out=set()
    for M in E:
        for f in d4(n):
            m={L[c]:M[f(*c)] for c in L}
            if all(frozenset(frozenset(m[a] for a in e) for e in g) in S for g in DE): out.add(tuple(m[i] for i in range(n*n)))
    return out
def order(p):
    k=1;q=p
    while q!=tuple(range(len(p))): q=tuple(p[i] for i in q);k+=1
    return k
def info(D,n):
    A=isos(D,D,n); G=[es(M,n) for M in D]
    I=[(order(a),sum(a[i]==i for i in range(n*n)),sum(frozenset(frozenset(a[x] for x in e) for e in g)==g for g in G)) for a in A]
    return A,Counter(I)
print('== Proposition 3.1: the three grid designs of order 7')
DS=[load(f,7) for f in ('data/k49_design_1.txt','data/k49_design_2.txt','data/k49_design_3.txt')]
for i,D in enumerate(DS):
    A,I=info(D,7); print(' design',i+1,'valid',valid(D,7),'|Aut|',len(A),'(order,fixed points,fixed grids):',dict(I))
for i,j in itertools.combinations(range(3),2): print(' isomorphisms',i+1,'->',j+1,':',len(isos(DS[i],DS[j],7)))
import random
random.seed(5); p=list(range(49)); random.shuffle(p)
R=[{c:p[v] for c,v in L.items()} for L in DS[0]]; random.shuffle(R)
print(' control: isomorphisms 1 -> relabelled 1:',len(isos(DS[0],R,7)))
B=[dict(L) for L in DS[0]]; B[3][(0,0)],B[3][(4,2)]=B[3][(4,2)],B[3][(0,0)]
print(' control: corrupted design valid',valid(B,7),'|Aut|',len(isos(B,B,7)))
