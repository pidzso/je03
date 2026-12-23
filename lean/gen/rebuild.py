# Rebuilds each design from its construction with integers only and compares it with the design file, cell by cell.
import os

def paths(n):      # n even: n/2 Hamiltonian paths of K_n
    return [[(i + ((k + 1) // 2 if k % 2 else -(k // 2))) % n for k in range(n)] for i in range(n // 2)]

def cycles(n):     # n odd: (n-1)/2 Hamiltonian cycles of K_n
    q = n - 1
    z = [0] + [v for k in range(1, q // 2 + 1) for v in ((k, -k) if k < q // 2 else (k,))]
    return [[(i + x) % q for x in z] + [q] for i in range(q // 2)]

A49 = [[38,30,5,7,15,19,48],[23,35,28,14,34,17,13],[1,21,0,29,40,11,10],[39,4,36,3,9,42,12],[2,27,26,37,18,8,44],[33,22,31,24,46,20,45],[6,25,41,32,16,47,43]]
B49 = [[25,44,37,36,41,13,33],[11,21,42,40,20,5,8],[27,9,22,46,35,10,32],[12,39,47,2,45,29,31],[38,14,1,43,28,48,34],[15,26,17,3,7,30,24],[23,16,6,4,0,19,18]]

def k49(src):
    return [[7 * (x // 7) + (x % 7 + t) % 7 for row in g for x in row] for g in (A49, B49) for t in range(7)]

def translates(D):  # copies 0 to 6 and 7 to 13 are the translates of the copies 0 and 7
    return D == [[7 * (x // 7) + (x % 7 + t) % 7 for x in g] for g in (D[0], D[7]) for t in range(7)]

def quarter(src, n):  # from the quarter of one base grid
    q, m = n - 1, n // 4
    t = list(map(int, open(os.path.join(src, 'quarter_%d.txt' % n)).read().split())); assert t[0] == n
    cells = [t[1 + 3 * i:4 + 3 * i] for i in range(n * n // 4)]
    psi = lambda p: (p[0] if p[0] == q else -p[0] % q, (p[1] + 1) % 4, p[2])
    L = {}
    for i, (a, w, j) in enumerate(cells):
        p = (a, 0, w)
        for _ in range(j): p = psi(p)
        x, y = divmod(i, n // 2)
        for _ in range(4):
            assert (x, y) not in L
            L[x, y] = p; p = psi(p); x, y = y, n - 1 - x
    D = []
    for k in range(q):
        for w in range(m):
            D.append([(a if a == q else (a + k) % q) * n + s * m + (u + w) % m
                      for x in range(n) for y in range(n) for a, s, u in [L[x, y]]])
    return D + [[a * n + b for a in H for b in H] for H in paths(n)]

def torus(n):
    H = cycles(n)
    return ([[a * n + b for a in A for b in A] for A in H] +
            [[A[(x + y) % n] * n + B[(x - y) % n] for x in range(n) for y in range(n)] for A in H for B in H])

def rect(D, z, k):  # copy i is the first copy moved by x -> x + i in each block of z consecutive points; the last point is fixed
    last = len(D[0]) - 1
    return [[x if x == last else x // z * z + (x % z + i) % z for x in D[0]] for i in range(k)]

def grid8(D):      # directions (1,m), m = 2..7 over GF(8), in pairs: 12 copies; the other 6 use the directions (1,0), (0,1), (1,1)
    def mul(a, b):
        r = 0
        for i in range(3):
            if b >> i & 1: r ^= a << i
        for i in (4, 3):
            if r >> i & 1: r ^= 0b1011 << (i - 3)
        return r
    out = []
    for m1, m2 in ((2, 3), (4, 5), (6, 7)):
        for H in paths(8):
            out.append([(u ^ w) * 8 + (mul(m1, u) ^ mul(m2, w)) for u in H for w in H])
    ok = True
    for g in D[:6]:
        for x in range(8):
            for y in range(8):
                for a, b in ((x + 1, y), (x, y + 1)):
                    if a < 8 and b < 8:
                        d = g[8 * x + y] ^ g[8 * a + b]
                        ok = ok and (d // 8 == 0 or d % 8 == 0 or d // 8 == d % 8)
    return ok and sorted(out) == sorted(D[6:])

def compare(name, D, src):
    f = {'k49_design': k49, 'k144_design': lambda s: quarter(s, 12), 'grid8_quarter_design': lambda s: quarter(s, 8),
         'torus15_design': lambda s: torus(15)}.get(name)
    if f:
        assert f(src) == D, name
        return 'equal to the rebuilt design'
    if name == 'grid8_design':
        assert grid8(D), name
        return 'copies 7 to 18 equal to the rebuilt ones, copies 1 to 6 use only the three directions of the base part'
    if name in ('k49_design_2', 'k49_design_3'):
        assert translates(D), name
        return 'equal to the translates of its copies 0 and 7'
    if name in ('design_5_25', 'grid4_design', 'grid16_design'):
        return 'not rebuilt'
    z = {'design_3_7': 5, 'design_3_11': 16, 'design_3_15': 22, 'design_5_9': 22}[name]
    assert rect(D, z, len(D)) == D, name
    return 'equal to the translates of its first copy (blocks of %d points)' % z
