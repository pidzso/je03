# Theorem B, d = 2: writes the (n,n)-torus design with the tori H_i [] H_i and H_i x H_j, n odd.
# File format: line 1 = "n n", then one torus per line, its labels row by row.
# usage: python build_torus_square.py n FILE
import sys
def walecki(n):                     # K_n, n odd, into (n-1)/2 Hamilton cycles
    q=n-1; out=[]
    for i in range(q//2):
        z=[0]
        for k in range(1,q//2+1):
            z.append(k); 
            if k<q//2: z.append(-k)
        out.append([(i+x)%q for x in z]+[q])
    return out
def design(n):
    H=walecki(n); T=[]
    for A in H: T.append([A[x]*n+A[y] for x in range(n) for y in range(n)])
    for A in H:
        for B in H: T.append([A[(x+y)%n]*n+B[(x-y)%n] for x in range(n) for y in range(n)])
    return T
n=int(sys.argv[1]); D=design(n)
with open(sys.argv[2],'w',newline='\n') as f:
    f.write(f'{n} {n}\n')
    for c in D: f.write(' '.join(map(str,c))+'\n')
print('written',sys.argv[2],len(D),'tori')
