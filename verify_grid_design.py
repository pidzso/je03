# Verifier of grid designs. Reads only the label files: line 1 = "n"; every other line = the n*n labels of one grid, row by row.
# Checks that every grid spans all points and that every pair of points is an edge exactly once.
# usage: python verify_grid_design.py FILE [FILE ...]
import sys, glob
def verify(fn):
    L=open(fn).read().split('\n'); n=int(L[0]); N=n*n
    seen=bytearray(N*N); tot=0; k=0; ok=True; rep=0
    for l in L[1:]:
        if not l.strip(): continue
        g=list(map(int,l.split())); k+=1
        if sorted(g)!=list(range(N)): return '%s: order %d, grid %d does not span: INVALID'%(fn,n,k)
        for i in range(n):
            for j in range(n):
                for (a,b) in ((i,j+1),(i+1,j)):
                    if a<n and b<n:
                        u,v=g[i*n+j],g[a*n+b]; u,v=min(u,v),max(u,v)
                        if seen[u*N+v]: ok=False; rep+=1
                        seen[u*N+v]=1; tot+=1
    ok=ok and tot==N*(N-1)//2
    return '%s: order %d, %d grids, %d edges of %d, repeated %d: %s'%(fn,n,k,tot,N*(N-1)//2,rep,'VALID' if ok else 'INVALID')
files=[f.replace('\\','/') for a in sys.argv[1:] for f in (sorted(glob.glob(a)) or [a])]    # patterns with * are expanded here
for f in files: print(verify(f),flush=True)
