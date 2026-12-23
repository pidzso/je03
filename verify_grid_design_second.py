# Second verifier of grid designs, written separately from verify_grid_design.py (the edges are kept as a set of pairs).
# File format: line 1 = "n"; every other line = the n*n labels of one grid, row by row.
# usage: python verify_grid_design_second.py FILE [FILE ...]
import sys, itertools, glob
files=[f.replace('\\','/') for a in sys.argv[1:] for f in (sorted(glob.glob(a)) or [a])]    # patterns with * are expanded here
for fn in files:
    L = [l.split() for l in open(fn) if l.strip()]
    n = int(L[0][0]); N = n * n; G = [list(map(int, r)) for r in L[1:]]
    ok = len(G) == n * (n + 1) // 4 and all(sorted(g) == list(range(N)) for g in G)
    E = set(); cnt = 0
    for g in G:
        for x, y in itertools.product(range(n), range(n)):
            for dx, dy in ((0, 1), (1, 0)):
                if x + dx < n and y + dy < n:
                    e = frozenset((g[x * n + y], g[(x + dx) * n + y + dy])); E.add(e); cnt += 1
    ok = ok and cnt == len(E) == N * (N - 1) // 2
    print(fn, 'n', n, 'grids', len(G), 'edges', cnt, 'distinct', len(E), 'OK' if ok else 'FAIL')
