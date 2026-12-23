# Builds the torus decompositions of the hand proofs and checks each edge by edge.
# usage: python torus_constructions.py powers    Theorem B: d = 2 for all odd n <= 35; d = 4 for n = 3, 5, 7; d = 8 for n = 3
#        python torus_constructions.py lift      Proposition 7.2: 17 instances
import sys, time
import torus_lib as L
bad=0; cnt=0
def chk(name,N,c,d):
    global bad,cnt
    t=time.time(); r=L.verify(N,c,d); bad+=not r[0]; cnt+=1; print(name,r[1],'VALID' if r[0] else 'INVALID','%.1fs'%(time.time()-t),flush=True)
p=sys.argv[1]
if p not in ('powers','lift'): sys.exit('unknown mode '+p)
if p=='powers':
    for n in range(3,36,2): chk('n=%d d=2:'%n,n*n,L.square(n),(n,n))
    for n,k in [(3,2),(5,2),(7,2),(3,3)]:
        N,d,G=L.power(n,k); assert len(G)==(N-1)//(2*len(d)); chk('n=%d d=%d:'%(n,len(d)),N,G,d)
    N,d,G=L.power(3,2); G[0]=G[0].copy(); G[0][[0,1]]=G[0][[1,0]]
    print('control, n=3 d=4 with two labels swapped, accepted:',L.verify(N,G,d))
if p=='lift':
    for m,n,rs in [(3,7,(3,5,7,9)),(3,11,(3,5)),(3,15,(3,5)),(5,9,(3,5)),(5,25,(3,))]:
        d,c=L.load('data/torus_%d_%d.txt'%(m,n)); assert d==(m,n)
        for r in rs: chk('(%d,%d) r=%d:'%(m,n,r),m*n*r*r,L.lift(m,n,c,r),(m*r,n*r))
    for n,rs in [(3,(3,5,7)),(5,(3,5)),(7,(3,))]:
        for r in rs: chk('(%d,%d) r=%d:'%(n,n,r),n*n*r*r,L.lift(n,n,list(L.square(n)),r),(n*r,n*r))
    d,c=L.load('data/torus_3_7.txt'); c[1]=c[0]
    print('control, lift of a (3,7) family with a repeated torus, accepted:',L.verify(189,L.lift(3,7,c,3),(9,21)))
d,c=L.load('data/torus_3_7.txt'); c[0]=c[0].copy(); c[0][0]=c[0][1]
print('control, a torus with one label twice, accepted:',L.verify(21,c,d))
print('instances',cnt,'invalid',bad,'RESULT','FAIL' if bad else 'PASS')
