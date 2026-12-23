import Mathlib

/-! The complete graph on 49 points splits into 14 copies of the 7 by 7 grid. -/

set_option linter.style.longLine false

namespace JE03

open SimpleGraph

/-! ### The central notion -/

/-- The graphs `F i` on the points of `G` split `G` into copies of `H`: each `F i` is isomorphic
to `H`, the edge sets of the `F i` are pairwise disjoint, and their union is the edge set of `G`. -/
structure Splits {V W ι : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (F : ι → SimpleGraph V) : Prop where
  copy : ∀ i, Nonempty (H ≃g F i)
  disjoint : ∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet
  cover : ⋃ i, (F i).edgeSet = G.edgeSet

/-- The `r` by `c` grid `P_r □ P_c`. -/
abbrev grid (r c : ℕ) : SimpleGraph (Fin r × Fin c) := pathGraph r □ pathGraph c

/-- The `r` by `c` torus `C_r □ C_c`. -/
abbrev torus (r c : ℕ) : SimpleGraph (Fin r × Fin c) := cycleGraph r □ cycleGraph c

/-! ### Labellings given by numerals

A labelling is a list of rows; a row is one numeral whose digits in base 1000, first cell first,
are the labels of its cells. -/

/-- The label in row `x`, column `y` of the labelling `g` with `c` columns. -/
def entry (c : ℕ) (g : List ℕ) (x y : ℕ) : ℕ := g.getD x 0 / 1000 ^ (c - 1 - y) % 1000

/-- The `i`-th labelling of the list `D`, as a function from the cells to `Fin N`. -/
def lab (N : ℕ) [NeZero N] {r c : ℕ} (D : List (List ℕ)) (i : ℕ) (p : Fin r × Fin c) : Fin N :=
  Fin.ofNat N (entry c (D.getD i []) p.1 p.2)

/-! ### A counting criterion -/

theorem splits_of_cover {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (H : SimpleGraph W) (lab : ι → W → V) (hbij : ∀ i, Function.Bijective (lab i))
    (m : ℕ) (Φ : ι × Fin m → Sym2 V)
    (hΦ : ∀ i p q, H.Adj p q → ∃ a, Φ (i, a) = s(lab i p, lab i q))
    (hcard : Fintype.card ι * m = (Fintype.card V).choose 2)
    (hcov : ∀ u v, u ≠ v → ∃ i p q, H.Adj p q ∧ lab i p = u ∧ lab i q = v) :
    Splits (⊤ : SimpleGraph V) H (fun i => H.map (lab i)) := by
  have hsub : (⊤ : SimpleGraph V).edgeFinset ⊆ Finset.univ.image Φ := by
    intro e he
    induction e with
    | h u v =>
      have huv : u ≠ v := by simpa using he
      obtain ⟨i, p, q, hpq, rfl, rfl⟩ := hcov u v huv
      obtain ⟨a, ha⟩ := hΦ i p q hpq
      exact Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, ha⟩
  have hinjΦ : Function.Injective Φ := by
    have h1 := Finset.card_le_card hsub
    rw [card_edgeFinset_top_eq_card_choose_two, ← hcard] at h1
    have h2 : (Finset.univ.image Φ).card = (Finset.univ : Finset (ι × Fin m)).card := by
      refine le_antisymm Finset.card_image_le ?_
      simpa using h1
    have h3 := Finset.card_image_iff.1 h2
    intro x y hxy
    exact h3 (by simp) (by simp) hxy
  have key : ∀ i e, e ∈ (H.map (lab i)).edgeSet → ∃ a, Φ (i, a) = e := by
    intro i e he
    induction e with
    | h u v =>
      obtain ⟨_, p, q, hpq, rfl, rfl⟩ := (map_adj' _ _ _ _).1 he
      exact hΦ i p q hpq
  refine ⟨fun i => ⟨⟨Equiv.ofBijective (lab i) (hbij i), ?_⟩⟩, ?_, ?_⟩
  · intro p q
    simp only [Equiv.ofBijective_apply, map_adj']
    constructor
    · rintro ⟨-, p', q', h, hp, hq⟩
      rwa [(hbij i).1 hp, (hbij i).1 hq] at h
    · intro h
      exact ⟨fun hh => h.ne ((hbij i).1 hh), p, q, h, rfl, rfl⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hi hj
    obtain ⟨a, ha⟩ := key i e hi
    obtain ⟨b, hb⟩ := key j e hj
    exact hij (congrArg Prod.fst (hinjΦ (ha.trans hb.symm)))
  · ext e
    induction e with
    | h u v =>
      simp only [Set.mem_iUnion, mem_edgeSet, top_adj]
      constructor
      · rintro ⟨i, h⟩
        exact h.ne
      · intro huv
        obtain ⟨i, p, q, hpq, rfl, rfl⟩ := hcov u v huv
        exact ⟨i, (map_adj' _ _ _ _).2 ⟨huv, p, q, hpq, rfl, rfl⟩⟩

/-! ### The check that the kernel evaluates

A set of numbers is stored as the number whose binary digits it marks. -/

/-- The union of the sets in the list. -/
def orAll (l : List ℕ) : ℕ := l.foldr Nat.lor 0

theorem testBit_orAll (l : List ℕ) (c : ℕ) :
    (orAll l).testBit c = true ↔ ∃ m ∈ l, m.testBit c = true := by
  induction l with
  | nil => simp [orAll]
  | cons a l ih =>
    have h : orAll (a :: l) = a ||| orAll l := rfl
    simp [h, Nat.testBit_or, ih]

/-- The cells of an `r` by `c` array. -/
def cells (r c : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun x => (List.range c).map fun y => (x, y)

/-- The edges of the grid: right neighbours, then lower neighbours. -/
def gridEdges (r c : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (cells r (c - 1)).map (fun p => (p, (p.1, p.2 + 1))) ++
    (cells (r - 1) c).map (fun p => (p, (p.1 + 1, p.2)))

/-- The edges of the torus: right neighbours, then lower neighbours, cyclically. -/
def torusEdges (r c : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (cells r c).map (fun p => (p, (p.1, (p.2 + 1) % c))) ++
    (cells r c).map (fun p => (p, ((p.1 + 1) % r, p.2)))

/-- The two ordered pairs `(u, v)`, `(v, u)` of the labels at the ends of the edge `e`, as the
numbers `u * N + v`, `v * N + u`. -/
def edgeBits (N c : ℕ) (g : List ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  Nat.lor (2 ^ (entry c g e.1.1 e.1.2 % N * N + entry c g e.2.1 e.2.2 % N))
    (2 ^ (entry c g e.2.1 e.2.2 % N * N + entry c g e.1.1 e.1.2 % N))

/-- `D` has `k` labellings; the numbers of cells and of edges are right; every labelling takes
every value below `N`; every ordered pair of different numbers below `N` occurs at an edge. -/
def check (k r c N : ℕ) (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (D : List (List ℕ)) : Bool :=
  Nat.beq D.length k && Nat.beq (r * c) N && Nat.beq (k * E.length) (N * (N - 1) / 2) &&
  (D.all fun g => Nat.beq (orAll ((cells r c).map fun p => 2 ^ (entry c g p.1 p.2 % N)))
    (2 ^ N - 1)) &&
  Nat.beq (Nat.lor (orAll (D.map fun g => orAll (E.map (edgeBits N c g))))
    (orAll ((List.range N).map fun u => 2 ^ (u * N + u)))) (2 ^ (N * N) - 1)

theorem mem_cells {r c : ℕ} {p : ℕ × ℕ} : p ∈ cells r c ↔ p.1 < r ∧ p.2 < c := by
  obtain ⟨x, y⟩ := p
  simp [cells]

theorem pair_eq {N a b u v : ℕ} (hb : b < N) (hv : v < N) (h : a * N + b = u * N + v) :
    a = u ∧ b = v := by
  have hN : 0 < N := by omega
  have h1 := congrArg (· / N) h
  have h2 := congrArg (· % N) h
  simp only [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hv,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hv, Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The check is sound, for every graph `H` on the cells whose edges are listed by `E`. -/
theorem splits_of_check {k r c N : ℕ} [NeZero N] (H : SimpleGraph (Fin r × Fin c))
    (E : List ((ℕ × ℕ) × (ℕ × ℕ))) (D : List (List ℕ))
    (hE : ∀ p q : Fin r × Fin c, H.Adj p q ↔
      (((p.1 : ℕ), (p.2 : ℕ)), ((q.1 : ℕ), (q.2 : ℕ))) ∈ E ∨
      (((q.1 : ℕ), (q.2 : ℕ)), ((p.1 : ℕ), (p.2 : ℕ))) ∈ E)
    (hr : ∀ e ∈ E, (e.1.1 < r ∧ e.1.2 < c) ∧ (e.2.1 < r ∧ e.2.2 < c))
    (hc : check k r c N E D = true) :
    Splits (⊤ : SimpleGraph (Fin N)) H (fun i : Fin k => H.map (lab N D i)) := by
  simp only [check, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨hk, hN⟩, hcard⟩, hlab⟩, hcov⟩ := hc
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hget : ∀ i : Fin k, D.getD i [] ∈ D := by
    intro i
    have : (i : ℕ) < D.length := hk ▸ i.2
    rw [List.getD_eq_getElem _ _ this]
    exact List.getElem_mem this
  refine splits_of_cover H _ ?_ E.length
    (fun x => s(Fin.ofNat N (entry c (D.getD x.1 []) (E[x.2]).1.1 (E[x.2]).1.2),
      Fin.ofNat N (entry c (D.getD x.1 []) (E[x.2]).2.1 (E[x.2]).2.2))) ?_ ?_ ?_
  · intro i
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by simp [hN]⟩
    intro u
    have h1 : (2 ^ N - 1).testBit u = true := by
      rw [Nat.testBit_two_pow_sub_one]; simp
    rw [← hlab _ (hget i), testBit_orAll] at h1
    obtain ⟨m, hm, hb⟩ := h1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
    have hp' := mem_cells.1 hp
    exact ⟨(⟨p.1, hp'.1⟩, ⟨p.2, hp'.2⟩), Fin.ext hb⟩
  · intro i p q hpq
    rcases (hE p q).1 hpq with h | h
    · obtain ⟨a, ha, h'⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨a, ha⟩, by simp [lab, h']⟩
    · obtain ⟨a, ha, h'⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨a, ha⟩, by simp [lab, h', Sym2.eq_swap]⟩
  · rw [Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right, hcard]
  · intro u v huv
    have huv' : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have h1 : (2 ^ (N * N) - 1).testBit (u * N + v) = true := by
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      have := u.2
      have := v.2
      nlinarith
    rw [← hcov] at h1
    change (_ ||| _ : ℕ).testBit _ = true at h1
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_orAll, testBit_orAll] at h1
    rcases h1 with ⟨m, hm, hb⟩ | ⟨m, hm, hb⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
      rw [testBit_orAll] at hb
      obtain ⟨m, hm, hb⟩ := hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
      have hbd := hr e he
      have hadj : H.Adj (⟨e.1.1, hbd.1.1⟩, ⟨e.1.2, hbd.1.2⟩) (⟨e.2.1, hbd.2.1⟩, ⟨e.2.2, hbd.2.2⟩) :=
        (hE _ _).2 (Or.inl he)
      change (_ ||| _ : ℕ).testBit _ = true at hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
        decide_eq_true_eq, decide_eq_true_eq] at hb
      rcases hb with hb | hb
      · obtain ⟨h2, h3⟩ := pair_eq (Nat.mod_lt _ hNpos) v.2 hb
        refine ⟨⟨i, hk ▸ hi⟩, _, _, hadj, Fin.ext ?_, Fin.ext ?_⟩
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h2
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h3
      · obtain ⟨h2, h3⟩ := pair_eq (Nat.mod_lt _ hNpos) v.2 hb
        refine ⟨⟨i, hk ▸ hi⟩, _, _, hadj.symm, Fin.ext ?_, Fin.ext ?_⟩
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h2
        · simpa [lab, List.getElem?_eq_getElem hi, Fin.ofNat] using h3
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
      obtain ⟨h2, h3⟩ := pair_eq (List.mem_range.1 hw) v.2 hb
      exact absurd (h2.symm.trans h3) huv'

/-- The check for copies of the grid. -/
theorem grid_splits {k r c N : ℕ} [NeZero N] (D : List (List ℕ))
    (hc : check k r c N (gridEdges r c) D = true) :
    Splits (⊤ : SimpleGraph (Fin N)) (grid r c) (fun i : Fin k => (grid r c).map (lab N D i)) := by
  refine splits_of_check _ _ D ?_ ?_ hc
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
    simp only [boxProd_adj, pathGraph_adj, gridEdges, List.mem_append, List.mem_map, mem_cells,
      Prod.exists, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rintro (⟨h | h, rfl⟩ | ⟨h | h, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, y, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨x', y, by omega, by omega, by omega⟩)
      · exact Or.inl (Or.inl ⟨x, y, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨x, y', by omega, by omega, by omega⟩)
    · rintro ((⟨a, b, h⟩ | ⟨a, b, h⟩) | (⟨a, b, h⟩ | ⟨a, b, h⟩)) <;> omega
  · intro e he
    simp only [gridEdges, List.mem_append, List.mem_map, mem_cells] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> dsimp only <;> omega

theorem cycle_adj {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ ((u : ℕ) + 1) % n = v ∨ ((v : ℕ) + 1) % n = u := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  have aux : ∀ a b, a < n → b < n → ((n - b + a) % n = 1 ↔ (b + 1) % n = a) := by
    intro a b ha hb
    have e1 : (b + 1) % n = if b + 1 = n then 0 else b + 1 := by
      split_ifs with h
      · simp [h]
      · exact Nat.mod_eq_of_lt (by omega)
    have e2 : (n - b + a) % n = if a < b then n - b + a else a - b := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show n - b + a = (a - b) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    split_ifs <;> omega
  rw [cycleGraph_adj', Fin.sub_def, Fin.sub_def]
  simp only [aux u v hu hv, aux v u hv hu]
  exact or_comm

/-- The check for copies of the torus. -/
theorem torus_splits {k r c N : ℕ} [NeZero N] (h2 : 2 ≤ r ∧ 2 ≤ c) (D : List (List ℕ))
    (hc : check k r c N (torusEdges r c) D = true) :
    Splits (⊤ : SimpleGraph (Fin N)) (torus r c)
      (fun i : Fin k => (torus r c).map (lab N D i)) := by
  refine splits_of_check _ _ D ?_ ?_ hc
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
    simp only [boxProd_adj, cycle_adj h2.1, cycle_adj h2.2, torusEdges, List.mem_append,
      List.mem_map, mem_cells, Prod.exists, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · rintro (⟨h | h, rfl⟩ | ⟨h | h, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, y, ⟨hx, hy⟩, ⟨rfl, rfl⟩, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨x', y, ⟨hx', hy⟩, ⟨rfl, rfl⟩, h, rfl⟩)
      · exact Or.inl (Or.inl ⟨x, y, ⟨hx, hy⟩, ⟨rfl, rfl⟩, rfl, h⟩)
      · exact Or.inr (Or.inl ⟨x, y', ⟨hx, hy'⟩, ⟨rfl, rfl⟩, rfl, h⟩)
    · rintro ((⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩ | ⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩) |
        (⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩ | ⟨a, b, -, ⟨rfl, rfl⟩, h, h'⟩)) <;> simp [h, h']
  · intro e he
    have hx := fun a => Nat.mod_lt a (show 0 < r by omega)
    have hy := fun a => Nat.mod_lt a (show 0 < c by omega)
    simp only [torusEdges, List.mem_append, List.mem_map, mem_cells] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨hp, hp.1, hy _⟩
    · exact ⟨hp, hx _, hp.2⟩

/-! ### The data and the theorems -/

/-- The 14 labellings of the 7 by 7 grid, row by row. -/
def k49Data : List (List ℕ) := [
  [038_030_005_007_015_019_048,
   023_035_028_014_034_017_013,
   001_021_000_029_040_011_010,
   039_004_036_003_009_042_012,
   002_027_026_037_018_008_044,
   033_022_031_024_046_020_045,
   006_025_041_032_016_047_043],
  [039_031_006_008_016_020_042,
   024_036_029_015_028_018_007,
   002_022_001_030_041_012_011,
   040_005_037_004_010_043_013,
   003_021_027_038_019_009_045,
   034_023_032_025_047_014_046,
   000_026_035_033_017_048_044],
  [040_032_000_009_017_014_043,
   025_037_030_016_029_019_008,
   003_023_002_031_035_013_012,
   041_006_038_005_011_044_007,
   004_022_021_039_020_010_046,
   028_024_033_026_048_015_047,
   001_027_036_034_018_042_045],
  [041_033_001_010_018_015_044,
   026_038_031_017_030_020_009,
   004_024_003_032_036_007_013,
   035_000_039_006_012_045_008,
   005_023_022_040_014_011_047,
   029_025_034_027_042_016_048,
   002_021_037_028_019_043_046],
  [035_034_002_011_019_016_045,
   027_039_032_018_031_014_010,
   005_025_004_033_037_008_007,
   036_001_040_000_013_046_009,
   006_024_023_041_015_012_048,
   030_026_028_021_043_017_042,
   003_022_038_029_020_044_047],
  [036_028_003_012_020_017_046,
   021_040_033_019_032_015_011,
   006_026_005_034_038_009_008,
   037_002_041_001_007_047_010,
   000_025_024_035_016_013_042,
   031_027_029_022_044_018_043,
   004_023_039_030_014_045_048],
  [037_029_004_013_014_018_047,
   022_041_034_020_033_016_012,
   000_027_006_028_039_010_009,
   038_003_035_002_008_048_011,
   001_026_025_036_017_007_043,
   032_021_030_023_045_019_044,
   005_024_040_031_015_046_042],
  [025_044_037_036_041_013_033,
   011_021_042_040_020_005_008,
   027_009_022_046_035_010_032,
   012_039_047_002_045_029_031,
   038_014_001_043_028_048_034,
   015_026_017_003_007_030_024,
   023_016_006_004_000_019_018],
  [026_045_038_037_035_007_034,
   012_022_043_041_014_006_009,
   021_010_023_047_036_011_033,
   013_040_048_003_046_030_032,
   039_015_002_044_029_042_028,
   016_027_018_004_008_031_025,
   024_017_000_005_001_020_019],
  [027_046_039_038_036_008_028,
   013_023_044_035_015_000_010,
   022_011_024_048_037_012_034,
   007_041_042_004_047_031_033,
   040_016_003_045_030_043_029,
   017_021_019_005_009_032_026,
   025_018_001_006_002_014_020],
  [021_047_040_039_037_009_029,
   007_024_045_036_016_001_011,
   023_012_025_042_038_013_028,
   008_035_043_005_048_032_034,
   041_017_004_046_031_044_030,
   018_022_020_006_010_033_027,
   026_019_002_000_003_015_014],
  [022_048_041_040_038_010_030,
   008_025_046_037_017_002_012,
   024_013_026_043_039_007_029,
   009_036_044_006_042_033_028,
   035_018_005_047_032_045_031,
   019_023_014_000_011_034_021,
   027_020_003_001_004_016_015],
  [023_042_035_041_039_011_031,
   009_026_047_038_018_003_013,
   025_007_027_044_040_008_030,
   010_037_045_000_043_034_029,
   036_019_006_048_033_046_032,
   020_024_015_001_012_028_022,
   021_014_004_002_005_017_016],
  [024_043_036_035_040_012_032,
   010_027_048_039_019_004_007,
   026_008_021_045_041_009_031,
   011_038_046_001_044_028_030,
   037_020_000_042_034_047_033,
   014_025_016_002_013_029_023,
   022_015_005_003_006_018_017]]

/-- The complete graph on 49 points splits into 14 copies of the 7 by 7 grid. -/
theorem k49_design :
    Splits (⊤ : SimpleGraph (Fin 49)) (grid 7 7)
      (fun i : Fin 14 => (grid 7 7).map (lab 49 k49Data i)) :=
  grid_splits k49Data (by decide +kernel)

/-- The same without the explicit copies. -/
theorem k49_design_exists :
    ∃ F : Fin 14 → SimpleGraph (Fin 49), Splits ⊤ (grid 7 7) F :=
  ⟨_, k49_design⟩

/-- The points are `7 * a + b` with class `a` and residue `b`; `shift t` adds `t` to the residue. -/
def shift (t x : ℕ) : ℕ := 7 * (x / 7) + (x % 7 + t) % 7

/-- The copies 0 to 6 are the images of copy 0 under the seven residue translations, and the
copies 7 to 13 are the images of copy 7. -/
theorem k49_translates : ∀ (s : Fin 2) (t : Fin 7) (p : Fin 7 × Fin 7),
    (lab 49 k49Data (7 * s + t) p : ℕ) = shift t (lab 49 k49Data (7 * s) p : ℕ) := by
  decide +kernel

end JE03

#print axioms JE03.k49_design
#print axioms JE03.k49_design_exists
#print axioms JE03.k49_translates
