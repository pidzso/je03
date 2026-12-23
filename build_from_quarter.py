# Proposition 6.1: expands a labelling of the top left quarter of the base grid into a grid design of order n = 4m.
# Quarter file: line 1 = n; then one line "A T J" per cell, row by row: the cell has the label psi^J(A,0,T), where A = n-1 stands for
# infinity; so its label (a,s,t) has a = (-1)^J A, s = J, t = T.
# Points: the number of (a,s,t) is a*n + s*m + t. Grids: the n(n-1)/4 images of the base grid under (a,s,t) -> (a+k,s,t+w), and
# the n/2 grids H_i [] H_i, H_i the Hamilton paths of Lemma 2.1.
# usage: python build_from_quarter.py QUARTERFILE FILE
import sys
L = open(sys.argv[1]).read().split('\n')
n = int(L[0]); q, m, h = n - 1, n // 4, n // 2
Q = [tuple(map(int, l.split())) for l in L[1:] if l.strip()]
assert len(Q) == h * h
def psi(lab, j):
    a, s, t = lab
    for _ in range(j % 4):
        a = a if a == q else (-a) % q
        s = (s + 1) % 4
    return (a, s, t)
base = [None] * (n * n)
for x in range(h):
    for y in range(h):
        A, T, J = Q[x * h + y]
        lab = psi((A, 0, T), J)
        cx, cy = x, y
        for k in range(4):
            base[cx * n + cy] = psi(lab, k)
            cx, cy = cy, n - 1 - cx
assert all(b is not None for b in base)
pid = lambda a, s, t: a * n + s * m + t
grids = []
for k in range(q):
    for w in range(m):
        grids.append([pid(a if a == q else (a + k) % q, s, (t + w) % m) for (a, s, t) in base])
def walecki(i):
    seq = [i]
    for k in range(1, n):
        step = (k + 1) // 2 if k % 2 else -(k // 2)
        seq.append((i + step) % n)
    return seq
for i in range(n // 2):
    hh = walecki(i)
    grids.append([hh[x] * n + hh[y] for x in range(n) for y in range(n)])
with open(sys.argv[2], 'w', newline='\n') as f:
    f.write('%d\n' % n)
    for g in grids:
        f.write(' '.join(map(str, g)) + '\n')
print('wrote', sys.argv[2], len(grids), 'grids, expected', n * (n + 1) // 4)
