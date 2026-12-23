# The inequalities of Section 5.5 for even d, in exact integers, for d = 2^a e with a <= 6, e <= 39 odd, q = 2^k, k = a+1, a+2, a+3 (k >= 2).
# The proof in the paper covers all parameters; this is a test of it. usage: python edmonds_inequalities.py
def run(c):   # inequality (1) with q(d-1)-c*d on the left; the paper has c = 1
    bad=0;n=0
    for a in range(1,7):
        for e in range(1,40,2):
            d=2**a*e
            if a>=2:
                hm=2**a-1; bad+= not(hm*9**a*e*e < 18**a*4**(e-1) or e*e>4**(e-1)); bad+= not 18**a<=2**((a+1)*(2**a-1)); bad+= not e<=2**(e-1)
                bad+= not (a+1)*(d-1)>=(a+1)*(2**a-1)+2*(e-1)
            for k in range(max(2,a+1),a+4):
                q=2**k; S=(q**d-1)//(q-1); s=(q**(d-1)-1)//(q-1)
                hs=[h for h in range(1,2**a,2) if (h*3**a*e-S)%2**a==0]; bad+= len(hs)!=1
                M=hs[0]*3**a*e; n+=1
                if a>=2: bad+= not hs[0]*9**a*e*e<q**(d-1)
                if d>2: bad+= not s>=M
                bad+= not s*(q*(d-1)-c*d)>=(d-1)*(M-1)
                if S%e==0: bad+= (S-M)%d!=0
    return n,bad
n,bad=run(1)
print('parameter triples (a,e,k):',n,'failures:',bad,'RESULT','FAIL' if bad else 'PASS')
# control: the same loop with c = 2 in inequality (1); it must report failures (d = 2, q = 4: there s = 1, M = 3)
cb=run(2)[1]
print('control, the same loop with q(d-1)-2d in place of q(d-1)-d in inequality (1), failures:',cb,'rejected' if cb else 'CONTROL FAILED')
