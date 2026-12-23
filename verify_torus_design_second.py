# Second verifier of torus designs, written separately from verify_torus_design.py (sorted array of all edges).
# File format: line 1 = "m n"; every other line = the m*n labels of one torus, row by row.
# For every file a copy with two swapped labels is tested as well; it must be reported as BAD.
# usage: python verify_torus_design_second.py FILE [FILE ...]
import sys, glob
import numpy as np
def check(D,N):
    """reads only the arrays: D shape (t,m,n)"""
    t,m,n=D.shape
    if m*n!=N or 4*t!=N-1: return "BAD count"
    for T in D:
        if not np.array_equal(np.sort(T.ravel()),np.arange(N)): return "BAD not spanning"
    a=np.concatenate([D.ravel(),D.ravel()]).astype(np.int64)
    b=np.concatenate([np.roll(D,-1,1).ravel(),np.roll(D,-1,2).ravel()]).astype(np.int64)
    c=np.sort(np.minimum(a,b)*N+np.maximum(a,b))
    if (a==b).any(): return "BAD loop"
    if len(c)!=N*(N-1)//2 or (c[1:]==c[:-1]).any(): return "BAD edge repeated or missing"
    return "VALID"
files=[f.replace('\\','/') for a in sys.argv[1:] for f in (sorted(glob.glob(a)) or [a])]    # patterns with * are expanded here
for f in files:
    a=np.array(open(f).read().split(),dtype=np.int64);m,n=map(int,a[:2]);a=a[2:]
    if len(a)%(m*n): print(f,"BAD length",len(a));continue
    D=a.reshape(-1,m,n);B=D.copy();B[0,0,0],B[0,0,1]=D[0,0,1],D[0,0,0]
    print(f,m,n,"tori",len(D),check(D,m*n),"| control, two labels swapped:",check(B,m*n),flush=True)
