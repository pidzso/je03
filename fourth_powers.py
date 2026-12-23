# Lemma 7.6: (1) the rows of Table 2 are fourth powers with sum 0, and the odd m < p for which no m fourth powers have sum 0, for all
# primes 13 <= p <= 89; (2) three fourth powers with sum 0 exist for the primes 97 <= p < 1500; (3) the inequality for k = 3, in
# integers, for p = 1 mod 4 up to 20000. usage: python fourth_powers.py
def H(p): return {pow(x,4,p) for x in range(1,p)}
L={13:"1,3,9;1,1,1,1,9;1,1,1,1,3,3,3",17:"1,1,16,16;1,1,1,1,13;1,1,1,1,1,13,16",29:"1,1,7,20;1,1,1,1,25;1,1,1,1,1,1,23",
37:"1,10,26;1,1,1,34;1,1,1,1,33",41:"1,1,16,23;1,1,1,1,37;1,1,1,1,1,18,18",53:"1,10,42;1,1,15,36;1,1,1,1,49",
61:"1,13,47;1,1,1,58;1,1,1,1,57",73:"1,1,71;1,1,2,69;1,1,1,1,69",89:"1,1,87;1,1,2,85;1,1,1,1,85"}
def ks(p,K):
    h=H(p);s={0};o=set()
    for k in range(1,K+1):
        s={(a+b)%p for a in s for b in h}
        if 0 in s:o.add(k)
    return o
pr=[p for p in range(5,1500) if p%4==1 and all(p%d for d in range(2,int(p**.5)+1))]
assert [p for p in pr if 13<=p<97]==list(L)
for p,t in L.items():
    h=H(p);bad=[r for r in t.split(";") if not(set(map(int,r.split(",")))<=h and sum(map(int,r.split(",")))%p==0)]
    o=ks(p,p-1); print("p =",p,"wrong rows of Table 2:",bad,"| odd m, 3<=m<p, without zero sum:",[k for k in range(3,p,2) if k not in o])
print("primes 97<=p<1500 without three fourth powers of sum 0:",[p for p in pr if p>=97 and 0 not in {(1+b+c)%p for b in H(p) for c in H(p)}])
# q^2/(3q+1) > (3 sqrt p+1)/4  <=> 4q^2-(3q+1) > 3(3q+1) sqrt p (squares, integers)
def g(p):
    q=(p-1)//4;a=4*q*q-3*q-1;return a>0 and a*a>9*(3*q+1)**2*p
print("inequality for k=3 fails for p in",[p for p in range(13,20001,4) if not g(p)])
h=H(13); print("control, the row 1,3,8 for p = 13 accepted:",{1,3,8}<=h and (1+3+8)%13==0)
