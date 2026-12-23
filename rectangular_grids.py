# Remark 9.4: all 2 <= m < n with mn <= 20000 for which 2mn-m-n divides mn(mn-1)/2. usage: python rectangular_grids.py
def L(B):
    out=[]
    for m in range(2,B):
        if m*(m+1)>B: break
        for n in range(m+1,B//m+1):
            N=m*n
            if (N*(N-1)//2)%(m*(n-1)+n*(m-1))==0: out.append((m,n))
    return out
print("pairs (m,n):",L(20000)); print("squares m=n<=40 that pass, must be n = 0, 3 mod 4:",[n for n in range(2,41) if (n*n*(n*n-1)//2)%(2*n*(n-1))==0])
print("control, squares m=n<=40 that fail, must be n = 1, 2 mod 4:",[n for n in range(2,41) if (n*n*(n*n-1)//2)%(2*n*(n-1))])
