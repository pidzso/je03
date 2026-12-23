# Second program for Remark 9.4: all 2 <= m < n, mn <= LIMIT, with (2mn-m-n) | mn(mn-1)/2, and the number of copies.
# usage: python rectangular_grids_second.py LIMIT [wrong]     with "wrong" the number of edges is taken as 2mn-m-n+1 (control)
import sys
L=int(sys.argv[1]); r=[]
for m in range(2,int(L**.5)+1):
    for n in range(m+1,L//m+1):
        e=2*m*n-m-n+(len(sys.argv)>2); t=m*n*(m*n-1)//2
        if t%e==0: r.append((m*n,m,n,t//e))
r.sort()
for x in r: print('mn=%d m=%d n=%d copies=%d'%x)
print(len(r),'rectangular shapes with mn <=',L)
