# Writes the eight Lean files from the design files. Run from the folder that holds the Lean files:
#   python gen/generate.py ../data
# The first part of every file is common.lean; Torus525.lean and Prop73.lean have general.lean after it.
# Each design is checked here first, with integers only: every copy is a bijection onto 0..N-1 and the edges of
# all copies are pairwise different and as many as the pairs of points. The tori of orders 3, 5 and 7 are built by
# rebuild.py; the other designs are read, and compared with their construction where rebuild.py has it.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rebuild
src = sys.argv[1]
def part(f): return open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f), encoding='utf-8').read()
common = part('common.lean'); general = part('general.lean')

def read(name, r, c, header):
    toks = open(os.path.join(src, name)).read().split()
    if header:
        h = list(map(int, header.split())); assert list(map(int, toks[:len(h)])) == h
        toks = toks[len(h):]
    t = list(map(int, toks)); N = r * c
    assert len(t) % N == 0
    return [t[i:i + N] for i in range(0, len(t), N)]

def verify(D, r, c, wrap):
    N = r * c; seen = set(); tot = 0
    for g in D:
        assert sorted(g) == list(range(N))
        for x in range(r):
            for y in range(c):
                for a, b in ((x, y + 1), (x + 1, y)):
                    if wrap: a %= r; b %= c
                    elif a == r or b == c: continue
                    seen.add(frozenset((g[x * c + y], g[a * c + b]))); tot += 1
    assert all(len(e) == 2 for e in seen) and tot == len(seen) == N * (N - 1) // 2
    return tot

def data(name, doc, D, r, c):
    assert max(map(max, D)) < 1000  # three digits per label
    def row(g, x): return '_'.join('%03d' % v for v in g[x * c:(x + 1) * c])
    return '/-- %s -/\ndef %s : List (List \u2115) := [\n' % (doc, name) + ',\n'.join(
        '  [' + ',\n   '.join(row(g, x) for x in range(r)) + ']' for g in D) + ']\n\n'

def theorem(name, doc, dn, k, r, c, wrap):
    H = ('torus' if wrap else 'grid') + ' %d %d' % (r, c); N = r * c
    f = 'torus_splits (by decide)' if wrap else 'grid_splits'
    return f'''/-- {doc} -/
theorem {name} :
    Splits (\u22a4 : SimpleGraph (Fin {N})) ({H})
      (fun i : Fin {k} => ({H}).map (lab {N} {dn} i)) :=
  {f} {dn} (by decide +kernel)

/-- The same without the explicit copies. -/
theorem {name}_exists :
    \u2203 F : Fin {k} \u2192 SimpleGraph (Fin {N}), Splits \u22a4 ({H}) F :=
  \u27e8_, {name}\u27e9

'''

def write(fn, title, body, names, blocks, lemmas):
    s = 'import Mathlib\n\n/-! %s -/\n\n' % title
    # the width of the data lines is the width of a row
    s += 'set_option linter.style.longLine false\n\n' + common.replace('end JE03\n', '') + ('\n' + general if lemmas else '') + '\n/-! ### The data and the theorems -/\n\n' + body
    s += 'end JE03\n\n' + ''.join('#print axioms JE03.%s\n' % n for n in names)
    open(fn, 'w', encoding='utf-8', newline='\n').write(s)
    print(fn, 'written:', '; '.join(blocks))

jobs = [
 ('K49Design.lean', 'The complete graph on 49 points splits into 14 copies of the 7 by 7 grid.',
   [('k49_design', 'k49Data', 'k49_design_1.txt', '7', 14, 7, 7, False)]),
 ('K144Design.lean', 'The complete graph on 144 points splits into 39 copies of the 12 by 12 grid.',
   [('k144_design', 'k144Data', 'k144_design.txt', '12', 39, 12, 12, False)]),
 ('Torus15.lean', 'The complete graph on 225 points splits into 56 copies of the 15 by 15 torus.',
   [('torus15_design', 'torus15Data', 'torus_15_15.txt', '15 15', 56, 15, 15, True)]),
 ('SmallTori.lean', 'Complete graphs on 21, 33 and 45 points split into copies of rectangular tori.',
   [('design_%d_%d' % (m, n), 'data_%d_%d' % (m, n), 'torus_%d_%d.txt' % (m, n), '%d %d' % (m, n),
     (m * n - 1) // 4, m, n, True) for m, n in ((3, 7), (3, 11), (3, 15), (5, 9))]),
 ('Grid8.lean', 'The complete graph on 64 points splits into 18 copies of the 8 by 8 grid.',
   [('grid8_design', 'grid8Data', 'grid_64.txt', '8', 18, 8, 8, False)]),
 ('Torus525.lean', 'The complete graph on 125 points splits into 31 copies of the 5 by 25 torus.',
   [('design_5_25', 'data_5_25', 'torus_5_25.txt', '5 25', 31, 5, 25, True)]),
 ('Prop73.lean', 'Every pair 3 <= m <= n with mn = 1 (mod 4) and mn <= 49 has an (m,n)-torus design.',
   [('design_%d_%d' % (m, n), 'data_%d_%d' % (m, n), 'torus_%d_%d.txt' % (m, n) if m < n else None, '%d %d' % (m, n),
     (m * n - 1) // 4, m, n, True) for m, n in ((3, 7), (3, 11), (3, 15), (5, 9), (3, 3), (5, 5), (7, 7))]),
 ('MoreGrids.lean', 'Further grid designs: the second and third design of order 7, and designs of order 4, 8 and 16.',
   [('k49_design_2', 'k49Data2', 'k49_design_2.txt', '7', 14, 7, 7, False),
    ('k49_design_3', 'k49Data3', 'k49_design_3.txt', '7', 14, 7, 7, False),
    ('grid4_design', 'grid4Data', 'grid_16.txt', '4', 5, 4, 4, False),
    ('grid8_quarter_design', 'grid8QuarterData', 'grid_64_from_quarter.txt', '8', 18, 8, 8, False),
    ('grid16_design', 'grid16Data', 'grid_256.txt', '16', 68, 16, 16, False)]),
]
shift = '''/-- The points are `7 * a + b` with class `a` and residue `b`; `shift t` adds `t` to the residue. -/
def shift (t x : \u2115) : \u2115 := 7 * (x / 7) + (x % 7 + t) % 7

'''
extra49 = shift + '''/-- The copies 0 to 6 are the images of copy 0 under the seven residue translations, and the
copies 7 to 13 are the images of copy 7. -/
theorem k49_translates : \u2200 (s : Fin 2) (t : Fin 7) (p : Fin 7 \u00d7 Fin 7),
    (lab 49 k49Data (7 * s + t) p : \u2115) = shift t (lab 49 k49Data (7 * s) p : \u2115) := by
  decide +kernel

'''
# more theorems at the end of a file: text, names
extra = {
 'Prop73.lean': ('''/-- Every pair `3 \u2264 m \u2264 n` with `m * n \u2261 1 (mod 4)` and `m * n \u2264 49` has an
`(m, n)`-torus design, with `(m * n - 1) / 4` tori. -/
theorem torus_designs_up_to_49 (m n : \u2115) (hm : 3 \u2264 m) (hmn : m \u2264 n) (h4 : m * n % 4 = 1)
    (h49 : m * n \u2264 49) :
    \u2203 F : Fin ((m * n - 1) / 4) \u2192 SimpleGraph (Fin (m * n)), Splits \u22a4 (torus m n) F := by
  have h1 : m \u2264 7 := by nlinarith
  have h2 : n \u2264 16 := by nlinarith
  interval_cases m <;> interval_cases n <;> first
    | omega
    | exact design_3_3_exists
    | exact design_3_7_exists
    | exact design_3_11_exists
    | exact design_3_15_exists
    | exact design_5_5_exists
    | exact design_5_9_exists
    | exact design_7_7_exists

''', ['torus_designs_up_to_49']),
 'MoreGrids.lean': (shift + '''/-- In the second design of order 7 the copies 0 to 6 are the images of copy 0 under the seven
residue translations, and the copies 7 to 13 are the images of copy 7. -/
theorem k49_translates_2 : \u2200 (s : Fin 2) (t : Fin 7) (p : Fin 7 \u00d7 Fin 7),
    (lab 49 k49Data2 (7 * s + t) p : \u2115) = shift t (lab 49 k49Data2 (7 * s) p : \u2115) := by
  decide +kernel

/-- The same for the third design of order 7. -/
theorem k49_translates_3 : \u2200 (s : Fin 2) (t : Fin 7) (p : Fin 7 \u00d7 Fin 7),
    (lab 49 k49Data3 (7 * s + t) p : \u2115) = shift t (lab 49 k49Data3 (7 * s) p : \u2115) := by
  decide +kernel

''', ['k49_translates_2', 'k49_translates_3']),
}
lemma_names = ['splits_card', 'torus_card_edges', 'torus_count', 'torus_design_necessary']
for fn, title, ds in jobs:
    body = ''; names = []; blocks = []
    for name, dn, f, hd, k, r, c, wrap in ds:
        D = read(f, r, c, hd) if f else rebuild.torus(r); assert len(D) == k
        e = verify(D, r, c, wrap)
        how = rebuild.compare(name, D, src) if f else 'built from Hamilton cycles'
        kind = 'torus' if wrap else 'grid'
        body += data(dn, 'The %d labellings of the %d by %d %s, row by row.' % (k, r, c, kind), D, r, c)
        body += theorem(name, 'The complete graph on %d points splits into %d copies of the %d by %d %s.' % (r * c, k, r, c, kind), dn, k, r, c, wrap)
        if name == 'k49_design': body += extra49
        names += [name, name + '_exists'] + (['k49_translates'] if name == 'k49_design' else [])
        blocks.append('%s%s, %d copies, %d different edges, %s' % (name, ' from ' + f if f else '', k, e, how))
    lemmas = fn in ('Torus525.lean', 'Prop73.lean')
    text, more = extra.get(fn, ('', []))
    write(fn, title, body + text, names + more + (lemma_names if lemmas else []), blocks, lemmas)
