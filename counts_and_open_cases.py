# Counts, numerical constants and lists of small cases that the paper states: Section 1, Proposition 3.3, Section 5.5, Lemma 7.6,
# Propositions 7.3 and 7.7, Section 9. The third line on Section 5.5 is a statement of README.md.
# One line per statement. Integers and fractions only.
# usage: python counts_and_open_cases.py
from fractions import Fraction as Fr
from math import gcd
allok=True
def line(text,ok,info=''):
    global allok; allok&=bool(ok); print(text+(': '+str(info) if info!='' else ''),'ok' if ok else 'WRONG')
def control(text,ok):   # a false statement put through the same function: it must not hold
    global allok; allok&=not ok; print(' control,',text,'accepted:',bool(ok))
def prime(p): return p>1 and all(p%t for t in range(2,p) if t*t<=p)

# Section 1: the edges are counted on the graphs themselves
def grid_edges(n): return len({frozenset((c,e)) for c in ((x,y) for x in range(n) for y in range(n)) for e in ((c[0]+1,c[1]),(c[0],c[1]+1)) if max(e)<n})
def torus_edges(m,n): return len({frozenset((c,e)) for c in ((x,y) for x in range(m) for y in range(n)) for e in (((c[0]+1)%m,c[1]),(c[0],(c[1]+1)%n))})
def grid_count(residues):   # K_{n^2}: the number of grids is n(n+1)/4, an integer exactly for n in the given residues modulo 4
    return all(Fr(n*n*(n*n-1)//2,grid_edges(n))==Fr(n*(n+1),4) and (n*(n+1)%4==0)==(n%4 in residues) for n in range(2,41))
def torus_count(m0):        # K_{mn}: the number of tori is (mn-1)/4
    return all(torus_edges(m,n)==2*m*n and Fr(m*n*(m*n-1)//2,torus_edges(m,n))==Fr(m*n-1,4) for m in range(m0,26) for n in range(m0,26))
line('Section 1: an n-grid has 2n(n-1) edges, 2 <= n <= 40',all(grid_edges(n)==2*n*(n-1) for n in range(2,41)))
line('Section 1: n(n+1)/4 grids, an integer if and only if n = 0 or 3 (mod 4), 2 <= n <= 40',grid_count((0,3)))
line('Section 1: an (m,n)-torus has 2mn edges, and a design has (mn-1)/4 tori, 3 <= m,n <= 25',torus_count(3))
control('the count of grids for n = 0 or 1 (mod 4)',grid_count((0,1)))
control('the count of tori with a side of length 2 allowed',torus_count(2))

# Proposition 3.3: the possible orders of the automorphism group
def orders(p): return [t for t in range(1,p) if t%2 and (p+1)//4%t==0]+[p]
want={11:[1,3,11],19:[1,5,19],23:[1,3,23]}
line('Proposition 3.3: possible orders for p = 11, 19, 23',all(prime(p) and p%4==3 and orders(p)==w for p,w in want.items()),[orders(p) for p in want])
control('the orders 1, 2, 23 for p = 23',orders(23)==[1,2,23])

# Section 5.5
def dirs(q,r): return (q**r-1)//(q-1)
line('Section 5.5: s_r/r is non-decreasing in r, q = 4, 8, ..., 256, r <= 40',all(Fr(dirs(q,r+1),r+1)>=Fr(dirs(q,r),r) for q in (4,8,16,32,64,128,256) for r in range(1,40)))
def special(q,d):           # a, e, h and M for even d
    a=0
    while d%2**(a+1)==0: a+=1
    e=d//2**a; H=[h for h in range(1,2**a,2) if (h*3**a*e-dirs(q,d))%2**a==0]; assert len(H)==1
    return a,e,H[0],H[0]*3**a*e
par=[(2**k,2**a*e) for a in range(1,7) for e in range(1,40,2) for k in range(max(2,a+1),a+4) if 2**a*e>2]
def small(shift):           # M <= q^(d-2), and the two bounds that give it
    for q,d in par:
        a,e,h,M=special(q,d)
        if not M<=q**(d-2-shift): return False
        if not (M==3*e<=4**(2*e-2) if a==1 else 3**a>=2**(a+1) and 3**a*M<2**((a+1)*(d-1)) and 2**((a+1)*(d-1))<=3**a*2**((a+1)*(d-2))): return False
    return True
line('Section 5.5: M <= q^(d-2) for d > 2, with the bounds for a = 1 and a >= 2, %d pairs (q,d)'%len(par),small(0))
control('M <= q^(d-4)',small(2))
adm=[(2**k,d) for k in range(2,33) for d in range(2,33,2) if k*d<=32 and 2**k*dirs(2**k,d)%(2*d)==0]
more=[(q,d,special(q,d)[2]) for q,d in adm if special(q,d)[2]>1]
line('Section 5.5: pairs (n,d) of Theorem C, d even, with n^d <= 2^32 that need h > 1 special sets, as (n,d,h)',more==[(16,8,3)],more)

# Lemma 7.6: constants for p >= 97, p = 4q+1; Theta(p) = (3 sqrt(p) + 1)/4, compared after squaring
def left(q): return Fr(q*q,3*q+1)
def theta_below(p,c): return 4*c>1 and 9*p<(4*c-1)**2
def at97(lo,hi): return left(24)==Fr(576,73)>lo and theta_below(97,hi)
line('Lemma 7.6: p = 97: 576/73 > 7.8 and Theta < 7.7',at97(Fr(78,10),Fr(77,10)))
control('576/73 > 7.9',at97(Fr(79,10),Fr(77,10)))
# left(q+1) - left(q) = 1/3 - 1/(3(3q+1)(3q+4)): both sides times (3q+1)(3q+4) are polynomials of degree at most 3, equal at 10 points
same=all(left(q+1)-left(q)==Fr(1,3)-Fr(1,3*(3*q+1)*(3*q+4)) for q in range(24,34))
line('Lemma 7.6: from p to p+4 the left side grows by more than 0.33 for all p >= 97',same and Fr(1,3)-Fr(1,3*73*76)>Fr(33,100))
# Theta(p+4) - Theta(p) = 3/(sqrt(p+4)+sqrt(p)) < 3/(2 sqrt(p)) <= 3/(2 sqrt(97)), which is below c if 9 < 4 c^2 97
def step(c): return 9<4*c*c*97
line('Lemma 7.6: from p to p+4 Theta grows by less than 0.16 for all p >= 97',step(Fr(16,100)))
control('this bound with 0.15',step(Fr(15,100)))

# Proposition 7.3 and Section 9: the pairs m <= n, mn = 1 (mod 4), mn <= B, that the results of the paper settle
B=400
allp=sorted(((m,n) for m in range(3,B) for n in range(m,B//m+1) if m*n%4==1),key=lambda t:(t[0]*t[1],t))
def open_pairs(computed):
    done=set(computed)|{(m,n) for m,n in allp if n%m==0 and (n<=m*m or prime(n//m)) and (m,n)!=(3,51)}          # Table 1, Theorem E
    return [(m,n) for m,n in allp if (m,n) not in done and not any(m%r==0==n%r and (m//r,n//r) in done for r in range(3,m//3+1,2))]   # Proposition 7.2
T1=[(3,7),(3,11),(3,15),(5,9)]
low=[t for t in allp if t[0]*t[1]<=49]
line('Proposition 7.3: the pairs with mn <= 49',low==sorted(T1+[(3,3),(5,5),(7,7)],key=lambda t:(t[0]*t[1],t)),low)
line('Proposition 7.3: each of them has a design by Table 1 or Theorem B',all(t in T1 or (t[0]==t[1] and t[0]%2==1) for t in low))
def smallest(computed):
    o=open_pairs(computed); return [t for t in o if t[1]%t[0]==0][:2],[t for t in o if gcd(*t)==1][:4]
want=([(3,27),(3,51)],[(3,19),(5,13),(3,23),(7,11)])
line('Section 9: the smallest open pairs with m | n, and the smallest open coprime pairs, ordered by mn',smallest(T1)==want,smallest(T1))
control('the same lists without the (3,11)-torus design',smallest([t for t in T1 if t!=(3,11)])==want)
known={3,7,12}|{2**k for k in range(2,10)}   # n = 3: no design; the others have one
o=[n for n in range(3,100) if n%4 in (0,3) and n not in known][:4]
line('Section 9: the smallest open orders of grid designs',o==[11,15,19,20],o)

# Proposition 7.7: an automorphism of prime order n without fixed points, n not dividing m, needs n = 1 (mod 4)
def excluded(m,n): return prime(n) and n%2 and m%n and m*n%4==1 and n%4!=1
line('Proposition 7.7: excluded are order 19 for (3,19), and orders 7 and 11 for (7,11)',excluded(3,19) and excluded(11,7) and excluded(7,11))
control('order 13 excluded for (5,13)',excluded(5,13))
print('RESULT','PASS' if allok else 'FAIL')
