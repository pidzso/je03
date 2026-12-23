# Lean files for the splittings of complete graphs into grids and tori

Every file compiles on its own and imports Mathlib only. The first part (the definition, the counting criterion, the check and its soundness) is the same text in each file; the last part is the data and the theorems. `Torus525.lean` and `Prop73.lean` each have, between these two parts, the same four general theorems on the number of edges.

| File | Content |
|---|---|
| `K49Design.lean` | K_49 into 14 copies of P_7 [] P_7 |
| `K144Design.lean` | K_144 into 39 copies of P_12 [] P_12 |
| `Torus15.lean` | K_225 into 56 copies of C_15 [] C_15 |
| `SmallTori.lean` | K_21, K_33, K_45, K_45 into copies of C_3 [] C_7, C_3 [] C_11, C_3 [] C_15, C_5 [] C_9 |
| `Grid8.lean` | K_64 into 18 copies of P_8 [] P_8 |
| `Torus525.lean` | K_125 into 31 copies of C_5 [] C_25; the number of tori of a torus design |
| `Prop73.lean` | K_mn into copies of C_m [] C_n for the seven pairs 3 <= m <= n with mn = 1 (mod 4) and mn <= 49, and the statement for all these pairs; the number of tori of a torus design |
| `MoreGrids.lean` | K_49 into 14 copies of P_7 [] P_7 in two further ways; K_16, K_64, K_256 into copies of P_4 [] P_4, P_8 [] P_8, P_16 [] P_16 |
| `gen/` | `common.lean` (first part of each file, by hand), `general.lean` (the four general theorems, by hand), `generate.py` (writes the eight files), `rebuild.py` (rebuilds designs from their constructions), `mutate.py` (for the mutation tests) |

This file is in ASCII: `iso` stands for the symbol of a graph isomorphism, `union` for the union over i, `top` for the greatest element, `[]` for the box product, `forall`, `!=` and `x` for the usual symbols.

## The central definition

`Splits G H F` is stated with Mathlib's `SimpleGraph`. The informal statement is "the edge set of G is partitioned into copies of H"; `F` is the family of the copies, as graphs on the points of G.

| Clause | Says |
|---|---|
| `copy : forall i, Nonempty (H iso F i)` | each `F i` is isomorphic to H by a bijection of all points, so each copy spans all points of G |
| `disjoint : forall i j, i != j -> Disjoint (F i).edgeSet (F j).edgeSet` | no edge lies in two copies |
| `cover : union i, (F i).edgeSet = G.edgeSet` | the copies together have exactly the edges of G |

In every theorem on a design G is `(top : SimpleGraph (Fin N))`, the complete graph on the N points 0, ..., N-1, and the number of copies is the size k of the index type `Fin k`. `grid r c` abbreviates `pathGraph r [] pathGraph c` and `torus r c` abbreviates `cycleGraph r [] cycleGraph c`, where `[]` is Mathlib's Cartesian (box) product. "P_n" is the path with n points.

The copies are explicit: `lab N D i` is the i-th labelling of the data `D`, a function from the cells `Fin r x Fin c` to `Fin N`, and the i-th copy is `H.map (lab N D i)`, the image of H under it. A labelling is a list of rows, a row is one numeral with three decimal digits per cell, first cell first: `038_030_005_007_015_019_048` is the row 38, 30, 5, 7, 15, 19, 48. `lab` reduces a label mod N, which changes nothing here since all labels are below N (checked by the generator; that each labelling is a bijection onto the N points is part of what Lean proves).

## How the proofs go

The counting criterion: if every pair of different points is the image of an edge of H under some labelling, and the number of labellings times the number of listed edges of H is N(N-1)/2, then no pair occurs twice, by counting. `check` is a function to `Bool` that collects the labels of each copy, and the ordered pairs at the ends of all edges, as binary digits of one natural number, and compares it with the full set; a soundness theorem proves that `check = true` gives `Splits`; two more theorems identify the listed edges with those of `pathGraph` and `cycleGraph`. The value of `check` is found by the kernel (`decide +kernel`). `torus_designs_up_to_49` goes through the finitely many pairs (m,n) and uses the theorem of the design in each case. The four general theorems count edges and use no data and no kernel evaluation: `splits_card` adds up the edges of the copies, `torus_card_edges` uses that every point of a torus has degree 4.

## Theorems

The column Paper names the statement of the paper.

| File | Lean name | Paper | Meaning |
|---|---|---|---|
| `K49Design.lean` | `k49_design` | Theorem A | the 14 listed copies split K_49 into copies of P_7 [] P_7 |
| `K49Design.lean` | `k49_design_exists` | Theorem A | K_49 splits into 14 copies of P_7 [] P_7 |
| `K49Design.lean` | `k49_translates` | Theorem A | with points 7a + b (class a, residue b), the copies 0 to 6 are the images of copy 0 under b -> b + t, t = 0, ..., 6, and the copies 7 to 13 those of copy 7; the copies 0 and 7 are the two base grids |
| `K144Design.lean` | `k144_design`, `k144_design_exists` | Theorem D | K_144 splits into 39 copies of P_12 [] P_12, explicitly and as an existence statement |
| `Torus15.lean` | `torus15_design`, `torus15_design_exists` | Theorem B, n = 15, d = 2 | K_225 splits into 56 copies of C_15 [] C_15 |
| `SmallTori.lean` | `design_3_7`, `design_3_7_exists` | Proposition 7.3, Table 1 | K_21 splits into 5 copies of C_3 [] C_7 |
| `SmallTori.lean` | `design_3_11`, `design_3_11_exists` | Proposition 7.3, Table 1 | K_33 splits into 8 copies of C_3 [] C_11 |
| `SmallTori.lean` | `design_3_15`, `design_3_15_exists` | Proposition 7.3, Table 1 | K_45 splits into 11 copies of C_3 [] C_15 |
| `SmallTori.lean` | `design_5_9`, `design_5_9_exists` | Proposition 7.3, Table 1 | K_45 splits into 11 copies of C_5 [] C_9 |
| `Grid8.lean` | `grid8_design`, `grid8_design_exists` | Theorem C, n = 8, d = 2 | K_64 splits into 18 copies of P_8 [] P_8 |
| `Torus525.lean` | `design_5_25`, `design_5_25_exists` | Proposition 7.4, k = r = 5 | K_125 splits into 31 copies of C_5 [] C_25 |
| `Prop73.lean` | `design_3_3`, `design_3_3_exists` | Theorem B, n = 3, d = 2 | K_9 splits into 2 copies of C_3 [] C_3 |
| `Prop73.lean` | `design_5_5`, `design_5_5_exists` | Theorem B, n = 5, d = 2 | K_25 splits into 6 copies of C_5 [] C_5 |
| `Prop73.lean` | `design_7_7`, `design_7_7_exists` | Theorem B, n = 7, d = 2 | K_49 splits into 12 copies of C_7 [] C_7 |
| `Prop73.lean` | `design_3_7`, `design_3_11`, `design_3_15`, `design_5_9`, each also with `_exists` | Proposition 7.3, Table 1 | the theorems of `SmallTori.lean`, repeated because no file imports another |
| `Prop73.lean` | `torus_designs_up_to_49` | Proposition 7.3, second sentence, first part, for m <= n | for all m, n with 3 <= m <= n, mn = 1 (mod 4) and mn <= 49, K_mn splits into (mn - 1)/4 copies of C_m [] C_n |
| `Torus525.lean`, `Prop73.lean` | `splits_card` | Section 1, the edge count | for finite graphs: if a finite family splits G into copies of H, the number of copies times the number of edges of H is the number of edges of G |
| `Torus525.lean`, `Prop73.lean` | `torus_card_edges` | Section 1, the edge count | C_m [] C_n has 2mn edges, for m, n >= 3 |
| `Torus525.lean`, `Prop73.lean` | `torus_count` | Section 1, second item of the list | if k graphs split K_mn into copies of C_m [] C_n, m, n >= 3, then 4k + 1 = mn, so k = (mn - 1)/4 |
| `Torus525.lean`, `Prop73.lean` | `torus_design_necessary` | Section 1, second item of the list | under the same assumption mn = 1 (mod 4) |
| `MoreGrids.lean` | `k49_design_2`, `k49_design_2_exists`, `k49_design_3`, `k49_design_3_exists` | the second and third design of Proposition 3.1: that they are designs | the 14 listed copies split K_49 into copies of P_7 [] P_7 |
| `MoreGrids.lean` | `k49_translates_2`, `k49_translates_3` | the same designs: that they consist of translates of two copies | as `k49_translates`: the copies 0 to 6 are the images of copy 0 under b -> b + t, t = 0, ..., 6, and the copies 7 to 13 those of copy 7 |
| `MoreGrids.lean` | `grid4_design`, `grid4_design_exists` | Theorem C, n = 4, d = 2 | K_16 splits into 5 copies of P_4 [] P_4 |
| `MoreGrids.lean` | `grid16_design`, `grid16_design_exists` | Theorem C, n = 16, d = 2 | K_256 splits into 68 copies of P_16 [] P_16 |
| `MoreGrids.lean` | `grid8_quarter_design`, `grid8_quarter_design_exists` | the grid design of order 8 of Section 6: that it is a design | K_64 splits into 18 copies of P_8 [] P_8 |

## Hypotheses that stand for unformalized steps

None.

## Not formalized

- The theorem for every odd n on C_n [] C_n and the theorem for every n = 2^k on P_n [] P_n: only the instances n = 3, 5, 7, 15 and n = 4, 8, 16, all with d = 2.
- That the copies come from the constructions of the paper: the Lean files take them as data, and only the three theorems on translates say more about them. In particular `grid8_quarter_design` does not say that its design comes from a quarter. Outside Lean, `gen/rebuild.py` builds the tori of `design_3_3`, `design_5_5` and `design_7_7`, rebuilds the designs of `Torus15.lean`, `K144Design.lean` and `grid8_quarter_design` in full and copies 7 to 18 (counted from 1) of `Grid8.lean`, and compares them; the designs of `design_5_25`, `grid4_design` and `grid16_design` are read from the label files and not rebuilt there.
- Proposition 7.3 for m > n (it follows by exchanging the two factors), and its last part, the designs for (3r,7r), (3r,11r), (3r,15r) and (5r,9r).
- Proposition 3.1 itself: that the three grid designs of order 7 are pairwise non-isomorphic, and their automorphism groups.
- The grid design of order 32: its labels go up to 1023, and a cell of a row numeral has three decimal digits.
- The first item of the list in Section 1: the number of grids of a grid design and the condition n = 0 or 3 (mod 4).
- All other statements of the paper.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions, copy the files into a folder, say `R/je03`, and run from the project root, for each file, `lake env lean R/je03/K49Design.lean`. The output is the list of axioms of the theorems: only `propext`, `Classical.choice` and `Quot.sound`. The eight files are written again, byte for byte, by `python gen/generate.py ../data`, run from this folder (Python 3, no packages); `../data` holds the label files. The program checks every design first and prints one line per file.

Run times (a Windows laptop, low priority; loading Mathlib and the general lemmas included) and peak working set of the Lean process:

| File | Seconds | Peak, MB |
|---|---|---|
| `K49Design.lean` | 76 | 3288 |
| `K144Design.lean` | 99 | 4052 |
| `Torus15.lean` | 121 | 5429 |
| `SmallTori.lean` | 83 | 3293 |
| `Grid8.lean` | 81 | 3372 |
| `Torus525.lean` | 62 | 3824 |
| `Prop73.lean` | 60 | 3336 |
| `MoreGrids.lean` | 122 | 6366 |

Mutation test: `python gen/mutate.py K49Design.lean k49Data Mutant.lean` writes a copy of the file with two neighbouring labels of the first copy swapped in the named data list. In the first five files this was done for each data list, in `Torus525.lean`, `Prop73.lean` and `MoreGrids.lean` for one each (`data_5_25`, `data_5_5`, `k49Data2`). Each time the compilation of the spoiled file ends with errors, and the axiom lines of the theorems that use the spoiled list show `sorryAx`. These failures are expected; they are the control of the formalization.
