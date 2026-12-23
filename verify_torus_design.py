# Verifier of torus designs. Reads only the label files: line 1 = "m n"; every other line = the m*n labels of one torus, row by row,
# rows and columns read cyclically. Checks that every torus spans all points and that every pair of points is an edge exactly once.
# usage: python verify_torus_design.py FILE [FILE ...]
import sys, glob
files=[f.replace('\\','/') for a in sys.argv[1:] for f in (sorted(glob.glob(a)) or [a])]    # patterns with * are expanded here
for fn in files:
    L=open(fn).read().split('\n'); m,n=map(int,L[0].split()); v=m*n
    seen=bytearray(v*v); ok=(m>=3 and n>=3); cnt=0; copies=0
    for s in L[1:]:
        if not s.strip(): continue
        a=list(map(int,s.split())); copies+=1
        ok&= sorted(a)==list(range(v))
        for x in range(m):
            for y in range(n):
                p=a[x*n+y]
                for q in (a[((x+1)%m)*n+y],a[x*n+(y+1)%n]):
                    k=min(p,q)*v+max(p,q)
                    if p==q or seen[k]: ok=False
                    seen[k]=1; cnt+=1
    ok&= cnt==v*(v-1)//2==sum(seen)
    print(fn,m,n,'tori',copies,'edges',cnt,'OK' if ok else 'FAIL')
