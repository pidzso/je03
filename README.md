# Supplementary programs for "Decomposing complete graphs into square grids and tori"

This folder holds the labels of the explicit designs, the programs and the Lean files of the paper `je03.tex`, `je03.pdf`. The paper decomposes complete graphs into copies of a product of two paths (an n-grid, P_n [] P_n) or of two cycles (an (m,n)-torus, C_m [] C_n); [] is the Cartesian product. Theorem A: K_49 decomposes into 14 copies of P_7 [] P_7; Proposition 3.1: three such designs are pairwise non-isomorphic, each with an automorphism group of order 7; Theorem 3.2 and Proposition 3.3 restrict the automorphism groups for odd n. Theorem B: for odd n and d a power of 2, K_{n^d} decomposes into copies of the d-fold power of C_n, among them K_225 into 56 copies of C_15 [] C_15. Theorem C: for n = 2^k >= 4, K_{n^d} decomposes into copies of the d-fold power of P_n if and only if 2d divides n(n^d-1)/(n-1); the proof uses Lemma 5.1 and Proposition 5.2, and Proposition 5.3 is a negative result for odd q. Theorem D: K_144 decomposes into 39 copies of P_12 [] P_12, an instance of the sufficient condition of Proposition 6.1. Theorem E: for m dividing n, with n <= m^2 or n/m prime and (m,n) not (3,51), an (m,n)-torus design exists if and only if mn = 1 (mod 4); it rests on Propositions 7.2 to 7.5. Proposition 7.7 restricts symmetric torus designs, and Remark 9.4 lists the five rectangular shapes with at most 20000 points that pass the edge count. Theorems A and D, Proposition 7.3 and the (5,25)-torus design are finite checks of labels; Proposition 3.1, the count for n = 4 in Section 6 and Remark 9.4 are decided by programs; everything else is proved by hand, and the programs test it on instances. One further program recomputes counts, constants and the smallest open cases that the paper states, and the smallest case of Theorem C that needs more than one special set, stated only here.

**Requirements.** Python 3 with numpy and, for `k49_isomorphisms_second.py` and `four_directions.py`, networkx; the programs were run with Python 3.14.11, numpy 2.5.5 and networkx 3.7. Run every command from this folder. The programs start no threads of their own; the run times were measured with numpy limited to 2 threads. Run times are from a Windows laptop; the largest memory measured was 405 MB. Each command prints to the screen. A run passes when its output has the expected text; the exit code is not the test: every command, the controls included, ends with exit code 0. Rows marked "must fail" are controls: the program is given a wrong object and must reject it. Commands that build a design write it into `data` again, with the same content.

**File formats.** Every design is a text file. Line 1 is the order n of a grid design, or m and n of a torus design; every other line is one copy, its labels row by row. The points are 0, ..., N-1. The points of a design of order 7 are 7c + r for class c and residue r. In `data/k144_design.txt` the point (a,s,t) of Section 6 is 12a + 3s + t, with a = 11 for infinity. A quarter file has n on line 1 and then one line `A T J` for each cell of the top left quarter, row by row; the label of the cell is psi^J(A,0,T), so (a,s,t) = ((-1)^J A, J, T), with A = n-1 for infinity. `verify_torus_design_second.py` ignores line breaks: it reads the labels as one sequence and cuts it into tori of mn labels.

**Two programs for one statement.** The two programs of each of these pairs are written separately, with the shared parts named below: `verify_grid_design.py` and `verify_grid_design_second.py` (a table of all pairs; a set of edges); `verify_torus_design.py` and `verify_torus_design_second.py` (a table of all pairs; a sorted list of all edges); `k49_isomorphisms.py` and `k49_isomorphisms_second.py` (the eight automorphisms of the grid found by backtracking; written down as maps); `build_from_quarter.py` and `quarter_check.py`; `torus_prime_quotient.py` and `torus_prime_quotient_second.py`; `rectangular_grids.py` and `rectangular_grids_second.py`. Shared are the line that expands the file arguments, in the two verifiers of grid designs and in the two verifiers of torus designs, and the loop of the function `order` (the order of a permutation) in the two `k49_isomorphisms` programs. The function `check` of `torus_prime_quotient_second.py` is a copy of that of `verify_torus_design_second.py`, so the 15 designs which that program builds are checked by this one function only. `check_printed_objects.py` shares no code with any of them; it reads the figures and tables from `je03.tex`.

## Verification of the label files

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorems A, C, D, Propositions 3.1 and 6.1 | nine grid designs: every grid spans all points, every pair of points is an edge exactly once | `python verify_grid_design.py data/grid_16.txt data/grid_64.txt data/grid_64_from_quarter.txt data/grid_256.txt data/grid_1024.txt data/k144_design.txt data/k49_design_1.txt data/k49_design_2.txt data/k49_design_3.txt` | nine lines ending in `repeated 0: VALID`, among them `order 7, 14 grids, 1176 edges of 1176`, `order 12, 39 grids, 10296 edges of 10296`, `order 32, 264 grids, 523776 edges of 523776` | under 1 s |
| the same | second program | `python verify_grid_design_second.py data/grid_16.txt data/grid_64.txt data/grid_64_from_quarter.txt data/grid_256.txt data/grid_1024.txt data/k144_design.txt data/k49_design_1.txt data/k49_design_2.txt data/k49_design_3.txt` | nine lines ending in `OK` | 2 s |
| the same | **Control, must fail.** two labels swapped in a design of order 7 and in the design of order 12 | `python verify_grid_design.py data/controls/k49_swapped.txt data/controls/k144_swapped.txt` | two lines ending in `repeated 3: INVALID` | under 1 s |
| the same | **Control, must fail.** second program, the same files | `python verify_grid_design_second.py data/controls/k49_swapped.txt data/controls/k144_swapped.txt` | `edges 1176 distinct 1173 FAIL`; `edges 10296 distinct 10293 FAIL` | under 1 s |
| Theorem B (n = 15, d = 2), Propositions 7.3 and 7.4 | six torus designs | `python verify_torus_design.py data/torus_15_15.txt data/torus_3_7.txt data/torus_3_11.txt data/torus_3_15.txt data/torus_5_9.txt data/torus_5_25.txt` | six lines ending in `OK`, among them `15 15 tori 56 edges 25200` and `5 25 tori 31 edges 7750` | 1 s |
| the same | second program | `python verify_torus_design_second.py data/torus_15_15.txt data/torus_3_7.txt data/torus_3_11.txt data/torus_3_15.txt data/torus_5_9.txt data/torus_5_25.txt` | six lines with `VALID` | under 1 s |
| the same | **Control, must fail.** in the same run: two labels swapped in each design | the same command | in each line `control, two labels swapped: BAD edge repeated or missing` | under 1 s |
| the same | **Control, must fail.** the (5,25)-torus design with two labels swapped, and with one torus missing | `python verify_torus_design.py data/controls/torus_5_25_swapped.txt data/controls/torus_5_25_one_missing.txt` | `tori 31 edges 7750 FAIL`; `tori 30 edges 7500 FAIL` | under 1 s |
| the same | **Control, must fail.** second program, the same files | `python verify_torus_design_second.py data/controls/torus_5_25_swapped.txt data/controls/torus_5_25_one_missing.txt` | `tori 31 BAD edge repeated or missing`; `tori 30 BAD count` | under 1 s |
| Theorems A and D, Section 5.3, Proposition 7.3, Lemma 7.6, count for n = 4 in Section 6 | Figures 1, 2, 3 and Tables 1, 2 as printed, read from `je03.tex`: the 168 orbits in the proof of Theorem A; the 72 edges, 27 unit squares and the sides of Figure 2; the hypothesis of Proposition 6.1 for Figure 3 and its dotted column; the rule for the orbits of edges for n = 4, 8, 12; the developed designs are valid and equal to the label files; the entries of Table 2 | `python check_printed_objects.py` | `Figure 1 (True, (14, 1176, 1176))`; `orbits 168`; three lines `orbit rule` with `True`; `Figure 3 rows 6 [6, 6, 6, 6, 6, 6] cond True design (True, (39, 10296, 10296))`; `n=4: labellings of the quarter that satisfy the hypothesis: 16 of 6144`; four lines `Table 1` with `equal to the file True` | under 1 s |
| the same | **Control, must fail.** in the same run: two labels swapped in Figures 1 and 3 and in Table 1, two side labels exchanged in Figure 2 | the same command | after each object `control` with `False` | under 1 s |

## Section 3: Theorem A and the automorphisms

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A, Proposition 3.1 | the grids A and B developed; the three designs; all 112 candidate maps for each pair of designs | `python k49_isomorphisms.py` | `grids A and B of Figure 1 developed: OK`; three lines `size 7 of 112 candidates`; three lines `0 of 112 candidates` | under 1 s |
| Theorem A, Proposition 3.1 | **Control, must fail.** in the same run: two entries swapped, a grid repeated, grid A used twice | the same command | `control swap two entries: edges missing: 3`; `control repeat a grid: edges missing: 84`; `control A twice: edges missing: 588` | under 1 s |
| Proposition 3.1 | control in the other direction, in the same run: a relabelled copy of design 1 must be found isomorphic | the same command | `control relabelled copy: valid OK isomorphisms 7 includes relabelling True` | under 1 s |
| Proposition 3.1 | second program | `python k49_isomorphisms_second.py` | for each design `valid True \|Aut\| 7`; `isomorphisms 1 -> 2 : 0`, `1 -> 3 : 0`, `2 -> 3 : 0`; `control: isomorphisms 1 -> relabelled 1: 7` | 1 s |
| Proposition 3.1 | **Control, must fail.** in the same run: two labels swapped | the same command | `control: corrupted design valid False \|Aut\| 1` | 1 s |
| Theorem 3.2 | first step of the hand proof, in the same run: for odd n no automorphism of the n-grid exchanges two adjacent cells; for even n some do | the same command | for n = 3, 5, 7 `automorphisms reversing an edge 0`, for n = 2, 4, 6, 8 the number 2; `n=2..59, odd n with a reversal: []` | 1 s |

## Section 4: Theorem B

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem B, n = 15, d = 2 | writes the torus design of order 15 | `python build_torus_square.py 15 data/torus_15_15.txt` | `written data/torus_15_15.txt 56 tori` | under 1 s |
| Theorem B | the construction for d = 2 and all odd n <= 35, for d = 4 and n = 3, 5, 7, and for d = 8 and n = 3, each decomposition checked edge by edge | `python torus_constructions.py powers` | 21 lines with `VALID`, the last `n=3 d=8: 410 copies, 21520080 edges VALID`; `instances 21 invalid 0 RESULT PASS` | 2 s |
| Theorem B | **Control, must fail.** in the same run: two labels swapped; a torus with one label twice | the same command | `accepted: (False, 'repeated edge, copy 1')`; `accepted: (False, 'not a bijection, copy 0')` | 2 s |

## Section 5: Theorem C

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem C, d = 2, n = 4 | writes the grid design of Section 5.3 | `python build_grid_power_of_two.py 2 data/grid_16.txt` | `order 4 grids 5 of them from the doubled splitting 3` | under 1 s |
| Theorem C, d = 2, n = 8 | the same | `python build_grid_power_of_two.py 3 data/grid_64.txt` | `order 8 grids 18 of them from the doubled splitting 6` | under 1 s |
| Theorem C, d = 2, n = 16 | the same | `python build_grid_power_of_two.py 4 data/grid_256.txt` | `order 16 grids 68 of them from the doubled splitting 12` | under 1 s |
| Theorem C, d = 2, n = 32 | the same | `python build_grid_power_of_two.py 5 data/grid_1024.txt` | `order 32 grids 264 of them from the doubled splitting 24` | under 1 s |
| Lemma 5.1, Proposition 5.2 | the splittings of Proposition 5.2 for a = 0, 1, 2 (the inductive step from a = 0 and from a = 1) and doublings by Lemma 5.1: every edge once, (S) and (F) | `python grid_splittings.py` | lines with `[True, True, True, True, True]` for `a 0 q 2`, `a 1 q 4`, `a 2 q 8` and the doublings; `RESULT PASS` | 12 s |
| Proposition 5.2 | **Control, must fail.** in the same run: first facets used in both coordinates | the same command | two lines `must fail: [True, False, True, True, False]` | 12 s |
| Theorem C, (n,d) = (4,2) | builds the decomposition of Section 5.5 and checks it edge by edge | `python grid_powers.py 2 2` | `K_16 into 5 copies of P_4^2: every edge once`; `RESULT PASS` | under 1 s |
| Theorem C, (8,2) | the same | `python grid_powers.py 3 2` | `K_64 into 18 copies of P_8^2: every edge once`; `RESULT PASS` | under 1 s |
| Theorem C, (16,2) | the same | `python grid_powers.py 4 2` | `K_256 into 68 copies of P_16^2: every edge once`; `RESULT PASS` | under 1 s |
| Theorem C, (32,2) | the same | `python grid_powers.py 5 2` | `K_1024 into 264 copies of P_32^2: every edge once`; `RESULT PASS` | under 1 s |
| Theorem C, (64,2) | the same | `python grid_powers.py 6 2` | `K_4096 into 1040 copies of P_64^2: every edge once`; `RESULT PASS` | 2 s |
| Theorem C, (4,3) | the same, odd d | `python grid_powers.py 2 3` | `K_64 into 14 copies of P_4^3: every edge once`; `RESULT PASS` | under 1 s |
| Theorem C, (16,3) | the same, odd d | `python grid_powers.py 4 3` | `K_4096 into 728 copies of P_16^3: every edge once`; `RESULT PASS` | 1 s |
| Theorem C, (8,4) | the same | `python grid_powers.py 3 4` | `K_4096 into 585 copies of P_8^4: every edge once`; `RESULT PASS` | 1 s |
| Theorem C, (4,6) | the same | `python grid_powers.py 2 6` | `K_4096 into 455 copies of P_4^6: every edge once`; `RESULT PASS` | 2 s |
| Theorem C | **Control, must fail.** in each of these nine runs: two labels swapped | the nine commands `python grid_powers.py ...` | `control, two labels swapped, rejected: dup` | as above |
| Theorem C, Section 5.5 | the inequalities for even d in exact integers for 360 parameter triples | `python edmonds_inequalities.py` | `parameter triples (a,e,k): 360 failures: 0 RESULT PASS` | 2 s |
| Theorem C, Section 5.5 | **Control, must fail.** in the same run: the same loop with d replaced by 2d in one place of inequality (1); it fails for d = 2, q = 4 | the same command | `failures: 1 rejected` | 2 s |
| Proposition 5.3 | q = 3: all pairs of edge-disjoint product grids; q = 5: all functions that count the ends, for one set of four directions (all 15 sets are equivalent under PGL(2,5)). No remaining graph is a grid | `python four_directions.py` | `disjoint pairs 243 leftover a grid: 0`; `quadruples 4100625 grid degree list: 0` | 3 s |
| Proposition 5.3 | control in the other direction, in the same run: the searches find objects that exist | the same command | `control: products with a disjoint product partner 54`; `control: quadruples with sum of squares 32: 625` | 3 s |

Of the nine runs of `grid_powers.py`, the seven with even d use one special set of directions (h = 1 in Section 5.5), and the two with d = 3 use none. For h > 1 only the inequalities are tested; the smallest such case, (n,d) = (16,8), has 16^8 points. `build_grid_power_of_two.py` finds the side labels of Figure 2 by a search, whose first result is the labelling of the figure.

## Section 6: Theorem D

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem D | writes the design of order 12 from its quarter | `python build_from_quarter.py data/quarter_12.txt data/k144_design.txt` | `39 grids, expected 39` | under 1 s |
| Section 6, n = 8 | writes a design of order 8 from its quarter | `python build_from_quarter.py data/quarter_8.txt data/grid_64_from_quarter.txt` | `18 grids, expected 18` | under 1 s |
| Theorem D, Proposition 6.1 | the design of order 12; for n = 4, 8, 12 no edge has a non-trivial stabiliser in the group; the hypothesis of Proposition 6.1 for the quarters n = 12 and n = 8, and the designs developed from them | `python quarter_check.py` | `39 copies, 10296 edges of 10296`; `non-identity stabilisers 0` three times; `66 orbits of 66`; `28 orbits of 28`; `common grids with data/k144_design.txt 39 of 39` | 1 s |
| Section 6, n = 4 | all 6144 labellings of the quarter tested, in the same run | the same command | `labellings 6144 satisfying the hypothesis 16` | 1 s |
| Theorem D, Proposition 6.1 | **Control, must fail.** in the same run: spoiled designs and quarters with two cells swapped | the same command | `control swap (False, 'edge repeated')`; `control drop (False, 'copies 38')`; `control, two cells swapped (False, '63 orbits of 66')` and `(False, '25 orbits of 28')` | 1 s |
| last paragraph of Section 6 | the rotation of a grid inside K_n x K_n preserves this part of the design, and extends to no automorphism of the whole design, for the quarters n = 12, n = 8 and the 16 quarters n = 4 | `python quarter_rotation.py` | `grids inside K_n x K_n: 33 of 39 ; rotation preserves this part for 33 , the whole design for 0`, and 17 further lines with `the whole design for 0` | 2 s |
| last paragraph of Section 6 | **Control, must fail.** in the same run: the transposition instead of the rotation | the same command | in each line `control, transposition instead of rotation preserves this part for 0` | 2 s |

## Section 7: Theorem E and rectangular tori

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 7.2 | 17 instances of the lifting, each checked edge by edge | `python torus_constructions.py lift` | 17 lines with `VALID`; `instances 17 invalid 0 RESULT PASS` | 1 s |
| Proposition 7.2 | **Control, must fail.** in the same run: the lift of a family with a repeated torus; a torus with one label twice | the same command | `accepted: (False, 'repeated edge, copy 11')`; `accepted: (False, 'not a bijection, copy 0')` | 1 s |
| Proposition 7.4 | the printed assignment: every class used once, for all 209 pairs k <= r with 7 <= r <= 59; 17 designs built and checked edge by edge | `python torus_small_quotient.py` | `pairs (k,r) with every class used once: 209 of 209`; 17 lines with `VALID`; `instances 17 RESULT PASS` | 1 min |
| Proposition 7.4 | **Control, must fail.** in the same run: one block with a wrong cycle; two labels swapped | the same command | `control, one block with a wrong cycle E_i, accepted: False`; `control, swapped labels, accepted: False` | 1 min |
| Proposition 7.5 | writes the designs for 19 pairs (m,p); (17,13) has m > p and is covered in the paper by Proposition 7.4 | `python torus_prime_quotient.py all data/prime_quotient` | 19 lines `written data/prime_quotient/...`, among them `(3,41) 92 tori` | 3 s |
| Proposition 7.5 | these 19 files | `python verify_torus_design.py data/prime_quotient/*.txt` | 19 lines ending in `OK` (16 lines before the command above is run) | 12 s |
| Proposition 7.5 | the same, second verifier | `python verify_torus_design_second.py data/prime_quotient/*.txt` | 19 lines with `VALID` (16 before the building command is run) | 4 s |
| Proposition 7.5 | **Control, must fail.** in the same run: two labels swapped in each design | the same command | in each line `control, two labels swapped: BAD edge repeated or missing` | 4 s |
| Proposition 7.5 | second program for the construction, 15 pairs (m,p), each design checked edge by edge | `python torus_prime_quotient_second.py` | 15 lines with `VALID`, among them `(3,29) tori 65` and `(3,41) tori 92`; `instances 15 valid 15 RESULT PASS` | 4 s |
| Proposition 7.5, Lemma 7.6 | **Control, must fail.** in the same run: two labels swapped and a torus repeated in each design; the ten rows of Lemma 7.6 with two entries exchanged | the same command | in each line twice `BAD edge repeated or missing`; `two entries exchanged: rejected` | 4 s |
| Lemma 7.6, Table 2 | the entries of Table 2; the odd m < p for which no m fourth powers have sum 0 (only m = 3 for p = 17, 29, 41); three fourth powers with sum 0 for the primes 97 <= p < 1500; the inequality of the proof for k = 3 and p <= 20000 | `python fourth_powers.py` | nine lines `wrong rows of Table 2: []`; `primes 97<=p<1500 without three fourth powers of sum 0: []`; the inequality fails only for numbers up to 89 | 4 s |
| Lemma 7.6, Table 2 | **Control, must fail.** in the same run: a wrong row | the same command | `control, the row 1,3,8 for p = 13 accepted: False` | 4 s |

## Section 9: Remark 9.4

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Remark 9.4 | all 2 <= m < n with mn <= 20000 | `python rectangular_grids.py` | `pairs (m,n): [(5, 45), (6, 21), (13, 325), (21, 861), (28, 217)]` | under 1 s |
| Remark 9.4 | **Control, must fail.** in the same run: squares with n = 1, 2 (mod 4) | the same command | `control, squares m=n<=40 that fail, must be n = 1, 2 mod 4: [2, 5, 6, 9, 10, ...` | under 1 s |
| Remark 9.4 | second program | `python rectangular_grids_second.py 20000` | five lines, `m=6 n=21`, `m=5 n=45`, `m=13 n=325`, `m=28 n=217`, `m=21 n=861`; `5 rectangular shapes with mn <= 20000` | under 1 s |
| Remark 9.4 | **Control, must fail.** a wrong number of edges, 2mn-m-n+1 | `python rectangular_grids_second.py 20000 wrong` | a different list, `9 rectangular shapes with mn <= 20000` | under 1 s |

## Counts, constants and open cases

All rows are parts of one run of `python counts_and_open_cases.py`, which ends with `RESULT PASS`; every line of a statement ends in `ok`.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Section 1 | the numbers of edges, counted on the graphs, and of copies: 2n(n-1) and n(n+1)/4 for the n-grid, n <= 40, an integer exactly for n = 0, 3 (mod 4); 2mn and (mn-1)/4 for the (m,n)-torus, m, n <= 25 | `python counts_and_open_cases.py` | three lines `Section 1` | 1 s |
| Proposition 3.3 | the possible orders of the group for p = 11, 19, 23 | the same command | `[[1, 3, 11], [1, 5, 19], [1, 3, 23]] ok` | 1 s |
| Section 5.5 | s_r/r is non-decreasing (q <= 256, r <= 40); M <= q^(d-2) for d > 2 with the two bounds that give it (357 pairs (q,d)); the pairs (n,d) with d even and n^d <= 2^32 that need more than one special set | the same command | three lines `Section 5.5`, the last with `[(16, 8, 3)]` for (n,d,h) | 1 s |
| Lemma 7.6 | the constants 7.8, 7.7, 0.33 and 0.16 of the case p >= 97, the last two for all p >= 97 | the same command | three lines `Lemma 7.6` | 1 s |
| Proposition 7.3 | the pairs m <= n with mn = 1 (mod 4) and mn <= 49, and that Table 1 and Theorem B cover them | the same command | `[(3, 3), (3, 7), (5, 5), (3, 11), (3, 15), (5, 9), (7, 7)] ok` | 1 s |
| Section 9 | the smallest pairs (m,n) and orders n that the results of the paper leave open | the same command | `([(3, 27), (3, 51)], [(3, 19), (5, 13), (3, 23), (7, 11)]) ok`; `[11, 15, 19, 20] ok` | 1 s |
| Proposition 7.7 | the examples (3,19) and (7,11) | the same command | the line `Proposition 7.7` | 1 s |
| the same statements | **Control, must fail.** in the same run: eight false statements, such as a wrong residue class in Section 1, 7.9 in place of 7.8, and the open pairs without the (3,11)-torus design | the same command | eight lines `control, ... accepted: False` | 1 s |

Proved by hand, with no program: Lemma 2.1 (its paths and cycles are checked through the designs built from them), Proposition 3.3, Lemma 7.1 (used by the programs for Propositions 7.4 and 7.5), Proposition 7.7 (only the examples given after Propositions 3.3 and 7.7 are recomputed), and the general statements of Theorems B, C and E.

## Folders and files

- `je03.tex`, `je03.pdf`: the paper.
- `torus_lib.py`: module of `torus_constructions.py`. `quarter_lib.py`: module of `quarter_check.py` and `quarter_rotation.py`. `grid_splittings.py` is also a module of `grid_powers.py`.
- `data`: `k49_design_1.txt`, `k49_design_2.txt`, `k49_design_3.txt` (the three grid designs of order 7, the first that of Theorem A); `grid_16.txt`, `grid_64.txt`, `grid_256.txt`, `grid_1024.txt` (grid designs of order 4, 8, 16, 32, named by the number of points); `k144_design.txt` and `quarter_12.txt` (Theorem D, Figure 3); `quarter_8.txt` and `grid_64_from_quarter.txt` (Section 6, n = 8); `torus_15_15.txt` (Theorem B); `torus_3_7.txt`, `torus_3_11.txt`, `torus_3_15.txt`, `torus_5_9.txt` (Proposition 7.3, Table 1); `torus_5_25.txt` (Proposition 7.4, k = r = 5).
- `data/prime_quotient`: 16 of the 19 designs of the row "writes the designs for 19 pairs" (Proposition 7.5), `torus_m_n.txt` with n = mp. The three largest, (7,203), (11,143) and (17,221), 21 MB together, are not kept; the building command writes them.
- `data/controls`: spoiled designs that the verifiers must reject.
- `lean`: the Lean files, see below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 8, eight files:

- `K49Design.lean`: Theorem A (`k49_design`), and that the 14 grids are the translates of two of them (`k49_translates`).
- `K144Design.lean`: Theorem D (`k144_design`).
- `Torus15.lean`: Theorem B for n = 15, d = 2 (`torus15_design`).
- `Grid8.lean`: Theorem C for n = 8, d = 2 (`grid8_design`).
- `SmallTori.lean`: Proposition 7.3, the four designs of Table 1 (`design_3_7`, `design_3_11`, `design_3_15`, `design_5_9`).
- `Torus525.lean`: Proposition 7.4 for k = r = 5, the (5,25)-torus design with 31 tori (`design_5_25`); and, for all m, n >= 3 and without computation, the necessary condition of Section 1: an (m,n)-torus design with k tori has 4k + 1 = mn (`torus_count`), so mn = 1 (mod 4) (`torus_design_necessary`); the proof uses that an (m,n)-torus has 2mn edges (`torus_card_edges`) and that the edges of the copies add up to those of the whole graph (`splits_card`).
- `Prop73.lean`: an (m,n)-torus design for each pair 3 <= m <= n with mn = 1 (mod 4) and mn <= 49, that is (3,3), (3,7), (3,11), (3,15), (5,5), (5,9), (7,7) (`torus_designs_up_to_49`); among them Theorem B for d = 2 and n = 3, 5, 7 (`design_3_3`, `design_5_5`, `design_7_7`).
- `MoreGrids.lean`: the second and the third design of Proposition 3.1 are grid designs made of the translates of two grids (`k49_design_2`, `k49_design_3`, `k49_translates_2`, `k49_translates_3`), not that the designs are non-isomorphic; Theorem C for d = 2 and n = 4, 16 (`grid4_design`, `grid16_design`); the grid design of order 8 of Section 6 (`grid8_quarter_design`), not that it comes from a quarter.

The labels enter these files as data. `lean/README.md` states what each theorem says, what is not formalized, the versions, and how to check the files; `lean/gen` holds the generator that writes the Lean files, and the program for the mutation tests.

## Exact arithmetic

Every result rests on exact arithmetic: Python integers and fractions of them, and numpy with integers of at most 64 bits, below their limit (the largest numbers are edge codes u*N + v with N <= 11109, and in `grid_splittings.py` codes of two 32-bit halves). The inequality of Lemma 7.6 that contains a square root is compared after squaring. Floating point appears only in the run times, in the bound int(sqrt(p)) of a trial division for primes p < 1500 (`fourth_powers.py`) and in a loop bound of `rectangular_grids_second.py`; in both places it is exact.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
